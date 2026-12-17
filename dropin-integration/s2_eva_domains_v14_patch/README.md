# Drop-In Layer 19 (`s2_eva_domains_v14_patch`): S2 Eva Domains Refactoring

Layer 19 is an additive drop-in patch layer composed read-only on top of the 18-layer stack ([`../s1_abstract_interp_v13_patch/README.md`](../s1_abstract_interp_v13_patch/README.md)). It refactors higher-order call wrappers, unfactored result decoders, local exception scopes, and anonymous hook closures across the nine S2 Eva domain stages (`octagons-verified`, `bitwise-offsm-verified`, `inout-sign-verified`, `gauges-verified`, `gauges-term-verified`, `equality-verified`, `symbolic-locs-verified`, `taint-verified`, `multidim-glue-verified`) with zero Rocq changes, zero vendored extracted files, and zero `dune` edits.

Final operation classes (`A1`, `A2`, `B`, `C`, `D`) are computed solely by [`../../tools/ledger/liveness.py`](../../tools/ledger/liveness.py) after offline fork synchronization, `wiring_audit.py fork`, and `coverage_run.py` / `live_coverage.py`.

## Architecture

Layer 19 consists of:

1. Two pairwise-disjoint unified diff patches under [`./patches/`](./patches/) covering three fork files:
   - [`./patches/offsm_inout_v14.patch`](./patches/offsm_inout_v14.patch) -- `plugins/eva/src/values/offsm_value.ml`, `plugins/eva/src/domains/inout_domain.ml` (`Bitwise_offsm_rocq`, `Inout_sign_core_rocq`)
   - [`./patches/taint_hooks_v14.patch`](./patches/taint_hooks_v14.patch) -- `plugins/eva/src/utils/engine_taint_hooks.ml` (`Taint_core_rocq`)
2. One additive adapter overlay under [`./patches/`](./patches/):
   - [`./patches/verified_taint_overlay_v14.patch`](./patches/verified_taint_overlay_v14.patch) -- applied to `plugins/verified_eva_domains/src/verified_taint.ml` immediately after read-only Layer 2 [`../engine_patch/verified-taint-overlay.patch`](../engine_patch/verified-taint-overlay.patch)
3. Eight refactored Eva domain adapters under [`../eva_plugins/`](../eva_plugins/):
   - [`../eva_plugins/verified_octagon/verified_octagon.ml`](../eva_plugins/verified_octagon/verified_octagon.ml)
   - [`../eva_plugins/verified_bitwise/verified_bitwise.ml`](../eva_plugins/verified_bitwise/verified_bitwise.ml)
   - [`../eva_plugins/verified_gauges/verified_gauges.ml`](../eva_plugins/verified_gauges/verified_gauges.ml)
   - [`../eva_plugins/verified_termination/verified_termination.ml`](../eva_plugins/verified_termination/verified_termination.ml)
   - [`../eva_plugins/verified_equality/verified_equality.ml`](../eva_plugins/verified_equality/verified_equality.ml)
   - [`../eva_plugins/verified_symbolic_locs/verified_symbolic_locs.ml`](../eva_plugins/verified_symbolic_locs/verified_symbolic_locs.ml)
   - [`../eva_plugins/verified_taint/verified_taint.ml`](../eva_plugins/verified_taint/verified_taint.ml)
   - [`../eva_plugins/verified_multidim/verified_multidim.ml`](../eva_plugins/verified_multidim/verified_multidim.ml)

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for provenance, hygiene guarantees, refactored adapter helpers, and explicit remaining adapter boundaries.

## Validation Summary

- **Offline Fork Sync, Manifest Audit, Assessment, Ptests, Saveload, Wiring Audit, Live Coverage, and Ratchet** (recorded in [`./s2_eva_domains_v14_report.json`](./s2_eva_domains_v14_report.json)):
  - Offline fork sync (`wire/s2-eva-domains-v14` at `2adc0e49c9`) and `audit_manifest.py`: `PASS` (`49` cores, `142` SHA-256 checksums, `364/364` patched upstream files, `0` hygiene/CRLF issues, `render_readme.py --check` current).
  - Verified Eva domain harnesses: `8/8` built-in domains registered, Track 1 `90/90` + Engine `32/32`, simultaneous 8-domain full-stack `109/109` (`0` crashes), Drop-In v10 Native Eva Tail `12/12` defects + `12/12` controls + `1/1` smoke (`0` crashes).
  - Upstream `ptests` (`72` suites, `3,317` cases): `PASS` (`3,045` identical, `129` soundness fixes, `113` precision diffs, `30` known unattributed, `0` unexpected; `143.1s`).
  - `tests/saveload` marshaling gate: `23/23` identical (`0` unexpected).
  - `wiring_audit.py fixtures` + `wiring_audit.py fork` + `coverage_run.py` + `live_coverage.py --import` + `build_ledger.py` + `ratchet.py --check --base-ref main`: `PASS` (`0` flagged sites, `0` blocking flags, `0` regressions, `0` Class D, `0` stale stages; S2 subtotal `18 A1 / 224 A2 / 0 B / 45 C`; repository Class A `550 -> 624` = `400 A1 + 224 A2`).

## Usage

Apply both upstream sub-patches on top of a Layer 1..18 Frama-C tree:

```bash
bash ./apply_s2_eva_domains_v14_patch.sh /path/to/Frama-C-Verification /path/to/frama-c
```

Apply a single upstream sub-patch (for example `taint_hooks_v14`):

```bash
bash ./apply_s2_eva_domains_v14_patch.sh --only taint_hooks_v14 /path/to/Frama-C-Verification /path/to/frama-c
```

Run the static composition and hygiene audit on host:

```bash
python ./s2_eva_domains_v14_report.py check-composition --repo ../..
```

Run the full offline validation script inside `framac-dropin-src:local` (`--network=none`):

```bash
bash ./run_s2_eva_domains_v14_dropin.sh /tmp/repo /home/opam/frama-c /tmp/s2_eva_domains_v14_out
```
