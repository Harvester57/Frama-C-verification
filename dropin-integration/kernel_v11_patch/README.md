# Drop-In Layer 16 (`kernel_v11_patch`): Complete Track 2 Kernel Abstract-Interpretation Wiring

Layer 16 is an additive drop-in patch layer composed read-only on top of the 15-layer 50-core stack ([`../glue_v10_patch/README.md`](../glue_v10_patch/README.md)). It wires all Wave 1 + Wave 2 verified Track 2 Rocq cores (`Ival_core_rocq`, `Fval_core_rocq`, `Offsetmap_core_rocq`, `Cvalue_core_rocq`, `Model_core_rocq`) across all 10 OCaml files under `src/kernel/services/abstract_interp/`.

## Architecture

Layer 16 consists of 5 pairwise-disjoint unified diff patches under [`./patches/`](./patches/) with zero vendored extracted files and zero `dune` edits:

1. [`./patches/int_interval_v11.patch`](./patches/int_interval_v11.patch) — `int_interval.ml` (`Ival_core_rocq`, fixes `#442`)
2. [`./patches/int_val_ival_v11.patch`](./patches/int_val_ival_v11.patch) — `int_val.ml`, `ival.ml` (`Cvalue_core_rocq`, fixes `#444` and Traps `#6`, `#7`, `#8`, `#9`)
3. [`./patches/fval_v11.patch`](./patches/fval_v11.patch) — `float_interval.ml`, `fval.ml` (`Fval_core_rocq`, fixes `#440` and Traps `#10`, `#11`)
4. [`./patches/cvalue_offsetmap_v11.patch`](./patches/cvalue_offsetmap_v11.patch) — `offsetmap.ml`, `cvalue.ml` (`Offsetmap_core_rocq` + `Cvalue_core_rocq` + `Model_core_rocq`, fixes residual `#7` and Traps `#12`, `#13`, `#14`)
5. [`./patches/model_lmap_v11.patch`](./patches/model_lmap_v11.patch) — `locations.ml`, `lmap.ml`, `lmap_bitwise.ml` (`Model_core_rocq`, fixes `#443` and Trap `#15`)

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for the full before/after function-level replacement table (`72 -> 297`, `+225` verified core operations wired) and explicit remaining scope boundaries.

## Validation Summary

Recorded in [`./kernel_v11_report.json`](./kernel_v11_report.json) and [`./ptests_classification.json`](./ptests_classification.json) inside offline `framac-dropin-src:local` (`--network=none`):

- **Build & Install**: `opam exec -- dune build @install` and `opam exec -- dune install --release --prefix /home/opam/.opam/5.5` succeeded with 0 errors.
- **Compiled OCaml API Probes** ([`./reproducers/probe_kernel_v11.ml`](./reproducers/probe_kernel_v11.ml)):
  - Layer 15 baseline: `25/30` passed (`5` failed: `int_interval_diff_if_one`, `defect_440_single_rounding_int_to_float`, `trap13_cvalue_cast_physical_sharing`, `defect_443_lmap_oob_paste_returns_bottom`, `trap15_lmap_bitwise_canonical_join`).
  - Layer 16 patched: `30/30` passed (`0` failed).
- **Paired C99 Eva Reproducers** ([`./reproducers/`](./reproducers/)):
  - [`./reproducers/defect_440_double_rounding.c`](./reproducers/defect_440_double_rounding.c) & [`./reproducers/control_440_exact_int_to_float.c`](./reproducers/control_440_exact_int_to_float.c): exact single-rounded `hit_exact = {1}` and `ok = {1}`.
  - [`./reproducers/defect_443_oob_paste.c`](./reproducers/defect_443_oob_paste.c) & [`./reproducers/control_443_inbounds_paste.c`](./reproducers/control_443_inbounds_paste.c): OOB paste reaches `NON TERMINATING FUNCTION` (`Bottom`); in-bounds paste yields `res = {33}`.
  - [`./reproducers/precision_trap8_and_residual7.c`](./reproducers/precision_trap8_and_residual7.c): precise bitwise intervals (`c_and = {0..7}`, `c_or = {8..11}`, `c_xor = {4..7}`) and tightened weak isotropic byte writes (`{0; 1; 256; 257}`).
- **Upstream `ptests`** (7 suites: `eva/value`, `eva/float`, `eva/builtins`, `eva/idct`, `tests/misc`, `tests/spec`, `tests/syntax`):
  - `3,258 / 3,258` logs compared, `0` new crashes, `0` unexpected regressions.
  - `5` classified diffs (3 sound precision improvements in `offsetmap.{0,1,2}` from `om_weak_update_node_step`, 2 1-ULP sound subdivision midpoint shifts in `nonlin.{1,2}` from `Fval_core_rocq.subdivide`).
  - Full suite wall time: `34.37s` (Layer 16) vs `40.091s` (Layer 15), ratio `0.8573x`.
- **Performance Benchmark** (9 Eva workloads, 1 warmup + 5 iterations):
  - Layer 15 median: `3.4014s` (min `3.0342s`).
  - Layer 16 median: `2.8332s` (min `2.6319s`).
  - Wall median ratio: `0.833x` (within `<= 1.05x` budget).

## Usage

Apply all 5 sub-patches on top of a Layer 1..15 Frama-C tree:

```bash
bash ./apply_kernel_v11_patch.sh /path/to/Frama-C-Verification /path/to/frama-c
```

Run the static composition & hygiene check on host:

```bash
python ./kernel_v11_report.py check-composition --repo ../..
```

Run the full offline validation suite inside `framac-dropin-src:local` (`--network=none`):

```bash
bash ./run_kernel_v11_dropin.sh /tmp/repo /home/opam/frama-c /tmp/kernel_v11_out
```
