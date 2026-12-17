# Drop-In Layer 17 (`wp_rte_ks_v12_patch`): WP, RTE, and KernelSpec Class A1 Promotion

Layer 17 is an additive drop-in patch layer composed read-only on top of the 16-layer stack ([`../kernel_v11_patch/README.md`](../kernel_v11_patch/README.md)). It eliminates native fallback branches, factors pure core-result decoders, extends 3 Rocq models (`KernelSpec_core`, `WpRegionWhy3_core`, `WpGap_core`) with closed soundness proofs, and cleans up the degenerate `api_memval_init []` call in `MemVal.ml`.

## Architecture

Layer 17 consists of 5 pairwise-disjoint unified diff patches under [`./patches/`](./patches/) across `23` fork files, with zero vendored extracted files and zero `dune` edits:

1. [`./patches/kernelspec_v12.patch`](./patches/kernelspec_v12.patch) -- `property_status.ml`, `statuses_by_call.ml`, `ghost_cfg.ml`, `classify.ml`, `value2acsl.ml` (`KernelSpec_core_rocq`)
2. [`./patches/rte_v12.patch`](./patches/rte_v12.patch) -- `alarms.ml`, `rte.ml`, `visit.ml` (`Rte_core_rocq`)
3. [`./patches/wp_backend_vc_v12.patch`](./patches/wp_backend_vc_v12.patch) -- `cfgInfos.ml`, `cfgCalculus.ml`, `TacSplit.ml`, `TacCompute.ml`, `TacHavoc.ml`, `ExportWhy3.ml`, `Cfloat.ml`, `LogicUsage.ml`, `ProverScript.ml` (`Wp_backend_core_rocq`, `Wp_vc_core_rocq`)
4. [`./patches/wp_region_alias_v12.patch`](./patches/wp_region_alias_v12.patch) -- `abstract_state.ml`, `ranges.ml`, `memory.ml`, `MemVal.ml` (`Wp_region_why3_core_rocq`)
5. [`./patches/wp_gap_v12.patch`](./patches/wp_gap_v12.patch) -- `TacBitrange.ml`, `LogicSemantics.ml` (`Wp_gap_core_rocq`)

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for provenance, hygiene checks, promoted operations, and remaining Tier 3 Class B boundaries.

## Validation Summary

Recorded in [`./wp_rte_ks_v12_report.json`](./wp_rte_ks_v12_report.json) inside offline `framac-dropin-src:local` (`--network=none`):

- **Phase 0 Performance and Parity Gates**:
  - `KS.api_merge` + `KS.api_consolidate` (`tests/spec`, `tests/misc`, `plugins/report/tests/report`): `16.22s` vs `18.95s` baseline (`0.8559x`), `406` cases, `0` unexpected diffs.
  - `WB.api_dead` hybrid (`n <= 64` via `WB.api_dead`, `n > 64` via precomputed `WB.closure`, zero `CheckPath`) + `WB.api_why3_name` + `WR.api_alias_inst_summary` (`20` WP/Region/Alias suites): `29.89s` vs `33.20s` baseline (`0.9003x`), `500` cases, `0` unexpected diffs.
  - RTE edge cases (`plugins/rte/tests/basic`, `plugins/rte/tests/manual`): `8.56s` vs `9.48s` baseline (`0.9030x`), `87` cases, `0` unexpected diffs.
- **Full Fork Build, Manifest Audit, and Assessment**:
  - `audit_manifest.py`: `364/364` patched upstream files equal to their layer patches applied to upstream base `861727a356`, `0` hygiene/CRLF issues.
  - `dune build @install` and `dune install --release`: `0` errors.
  - `run_fork_assessment.py --ptests` (`72` suites): `3045/3317` identical, `129` soundness fixes, `113` precision diffs, `30` known unattributed, `0` unexpected diffs (`146.0s`).
- **Offline Wiring Audit, Live Coverage, and Ratchet**:
  - `wiring_audit.py fixtures`: passed unchanged.
  - `wiring_audit.py fork`: `1033/1033` typed trees read, `0` blocking flags on promoted sites.
  - 7-stage measured ledger subtotal: `57 A1 / 9 B / 172 C` (`+34 A1` from `23 / 44 / 171`); repository Class A: `472` (`313 A1 + 159 A2`), `0` regressions.

## Usage

Apply all 5 sub-patches on top of a Layer 1..16 Frama-C tree:

```bash
bash ./apply_wp_rte_ks_v12_patch.sh /path/to/Frama-C-Verification /path/to/frama-c
```

Run the static composition and hygiene audit on host:

```bash
python ./wp_rte_ks_v12_report.py check-composition --repo ../..
```

Run the full offline validation script inside `framac-dropin-src:local` (`--network=none`):

```bash
bash ./run_wp_rte_ks_v12_dropin.sh /tmp/repo /home/opam/frama-c /tmp/wp_rte_ks_v12_out
```
