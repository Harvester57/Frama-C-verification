# Drop-In Layer 18 (`s1_abstract_interp_v13_patch`): S1 Abstract Interpretation Class A1 Promotion

Layer 18 is an additive drop-in patch layer composed read-only on top of the 17-layer stack ([`../wp_rte_ks_v12_patch/README.md`](../wp_rte_ks_v12_patch/README.md)). It removes native fallback branches and physical-equality shortcuts, factors pure core-result decoders and top-level step adapters, and extends 5 Rocq models (`Fval_core`, `BuiltinsFloat_core`, `Cvalue_core`, `Offsetmap_core`, `Model_core`) with closed soundness proofs across the six S1 abstract-interpretation stages (`fval-verified`, `ival-verified`, `cvalue-verified`, `offsetmap-verified`, `model-verified`, `hptmap-verified`) and companion `builtins-float-verified`.

## Architecture

Layer 18 consists of 5 pairwise-disjoint unified diff patches under [`./patches/`](./patches/) across 13 fork files, with zero vendored extracted files and zero `dune` edits:

1. [`./patches/fval_v13.patch`](./patches/fval_v13.patch) -- `float_interval.ml`, `fval.ml`, `builtins_watchpoint.ml` (`Fval_core_rocq`, `Builtins_float_core_rocq`)
2. [`./patches/ival_cvalue_v13.patch`](./patches/ival_cvalue_v13.patch) -- `int_interval.ml`, `int_val.ml`, `ival.ml`, `cvalue.ml`, `cvalue_forward.ml`, `cvalue_backward.ml` (`Ival_core_rocq`, `Cvalue_core_rocq`, `Offsetmap_core_rocq`)
3. [`./patches/offsetmap_v13.patch`](./patches/offsetmap_v13.patch) -- `offsetmap.ml` (`Offsetmap_core_rocq`, `Model_core_rocq`)
4. [`./patches/model_lmap_v13.patch`](./patches/model_lmap_v13.patch) -- `lmap.ml`, `lmap_bitwise.ml` (`Model_core_rocq`)
5. [`./patches/hptmap_v13.patch`](./patches/hptmap_v13.patch) -- `hptmap.ml` (`Hptmap_core_rocq`)

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for provenance, hygiene guarantees, refactored operations, and remaining adapter boundaries.

## Validation Summary

- **Phase 0 Performance and Parity Gate** (offline `framac-dropin-src:local`, `--network=none`, `dev/test.sh -f -j 8` on `plugins/eva/tests/{value,float,builtins,idct}` and `tests/misc`):
  - Baseline best wall time: `27.137s` (`30.322s`, `27.137s`, `132` known baseline diff lines).
  - All 9 shortcuts removed best wall time: `27.132s` (`28.204s`, `27.132s`), wall ratio `0.9998x` (`<= 1.05x`), `0` new diffs.
- **Full Fork Build, Ptests, Saveload, Benchmark, Wiring Audit, Live Coverage, and Ratchet** (recorded in [`./s1_abstract_interp_v13_report.json`](./s1_abstract_interp_v13_report.json)):
  - Offline fork sync (`wire/s1-abstract-interp-v13` at `fa71451b08`) and `audit_manifest.py`: `PASS` (`49` cores, `142` SHA-256 checksums, `364/364` patched upstream files, `0` hygiene/CRLF issues).
  - Upstream `ptests` (`72` suites, `3,317` cases): `PASS` (`3,045` identical, `129` soundness fixes, `113` precision diffs, `30` known unattributed, `0` unexpected).
  - `tests/saveload` marshaling gate: `23/23` identical (`0` unexpected).
  - `realworld-benchmark` (`core-eva-rte`, Layer 18 vs Layer 17 across `19/19` targets): `wall_ratio_max = 1.0331x` (`<= 1.05x`), `rss_ratio_median = 1.0002x`, `rss_ratio_max = 1.0066x`, `minor_words_ratio_median = 1.0024x`.
  - `wiring_audit.py fixtures` + `wiring_audit.py fork` + `coverage_run.py` + `live_coverage.py --import` + `ratchet.py --check --base-ref main`: `PASS` (`0` blocking flags, `0` regressions, `0` Class D, `0` stale stages; S1 subtotal `249 A1 / 0 B / 63 C`; `builtins-float-verified` `12 A1 / 1 B / 19 C`; repository Class A `472 -> 550` = `391 A1 + 159 A2`).

## Usage

Apply all 5 sub-patches on top of a Layer 1..17 Frama-C tree:

```bash
bash ./apply_s1_abstract_interp_v13_patch.sh /path/to/Frama-C-Verification /path/to/frama-c
```

Apply a single sub-patch (for example `hptmap_v13`):

```bash
bash ./apply_s1_abstract_interp_v13_patch.sh --only hptmap_v13 /path/to/Frama-C-Verification /path/to/frama-c
```

Run the static composition and hygiene audit on host:

```bash
python ./s1_abstract_interp_v13_report.py check-composition --repo ../..
```

Run the full offline validation script inside `framac-dropin-src:local` (`--network=none`):

```bash
bash ./run_s1_abstract_interp_v13_dropin.sh /tmp/repo /home/opam/frama-c /tmp/s1_abstract_interp_v13_out
```
