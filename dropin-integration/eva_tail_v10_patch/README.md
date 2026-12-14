# Additive Verified Eva Tail Layer (`eva_tail_v10_patch`, 50-Core Unified Stack)

This directory extends the 13-layer 48-core verified Frama-C stack (`kernel_patch` + `engine_patch` + `non_eva_patch` + `v4_patch` + `v5_patch` + `hptmap_kernel_patch` + `v6_patch` + [`../eva_ext_patch/README.md`](../eva_ext_patch/README.md) + [`../eva_core_v7_patch/README.md`](../eva_core_v7_patch/README.md) + [`../wp_full_v8_patch/README.md`](../wp_full_v8_patch/README.md) + [`../cil_acsl_full_v8_patch/README.md`](../cil_acsl_full_v8_patch/README.md) + [`../wp_gap_v9_patch/README.md`](../wp_gap_v9_patch/README.md) + [`../eva_gap_v9_patch/README.md`](../eva_gap_v9_patch/README.md)) as Layer v10 by wiring `2` newly linked Eva tail cores (`InoutSign_core`, `BitwiseOffsm_core` via `frama-c.verified_eva_v10_cores`) and `2` already-linked kernel cores (`BuiltinsFloat_core`, `Cvalue_core` via `frama-c.verified_cores`) directly into `plugins/eva/src/` of Frama-C `35.0~~dev` (`framac-dropin-src:local`) to produce a **50-core unified Frama-C binary**:

1. **`BuiltinsFloat_core` (`#107`, `#110`):** Routes `Frama_C_builtin_split` arbitrary-precision split levels (`>= 2^62`) through `Builtins_float_core_rocq.api_aux_split` / `ocaml_max_int` (eliminating uncaught `Z.Overflow`) and `Frama_C_watch_value` / `Frama_C_watch_cardinal` through `Builtins_float_core_rocq.api_add_watch` (warning cleanly with exit `0` instead of fatal abort exit `4` on non-constant size/count).
2. **`Cvalue_core` (`assume_pointer`, `backward_binop`):** Routes `Cvalue_forward.assume_pointer` through `Cvalue_core_rocq.api_assume_pointer` (fixing `assume_pointer({1.0})` so non-zero floats return `` `False `` instead of `` `Unknown {0} ``) and `Cvalue_backward.backward_binop` through `Cvalue_core_rocq.api_backward_binop` (eliminating `Assert_failure` on `Ival.Float` `res_value`).
3. **`InoutSign_core` (`#114`, `#115`, `#116`):** Routes `Inout_domain` call-argument/function-pointer reads, recursive call `\copy<...>` substitutions, and `GlobalInit` entry-point initializers through `Inout_sign_core_rocq.{api_io,api_io_view,api_catenate,api_io_assume,api_io_entry_state,api_io_finalize_call,insert_itv,itv_of_list}` while preserving `eva_gap_v9_patch`'s `#436` `Eva_gap_core_rocq` hunks.
4. **`BitwiseOffsm_core` (`#35`--`#37`, `#39`--`#40`):** Routes native `Offsm_value` (`merge_list`, `read_bit`, `sign_bit`/`signed_default`, `map2`) and `Offsm_domain.D.store` (`Top`-size stores) through `Bitwise_offsm_rocq.{api_ov_inject,api_ov_read_bit,mk_norm_slice,slice_restrict,ov_map2,om_size,ov_sign_bit,ov_signed_default,api_bw_store}`, bringing verified bitwise offsetmap semantics directly to native `-eva-domains bitwise`.

All earlier 13 drop-in layers remain 100% read-only and untouched; all `5` sub-patches are strictly restricted to `plugins/eva/src/` (`8` files total, pairwise file-disjoint, zero edits to `src/kernel/`, `src/lib/`, `share/libc/`, `plugins/wp/`, `plugins/region/`, or `src/lib/qed/`).

## Architecture & Files

| File | Role |
| :--- | :--- |
| [`./verified_eva_v10_cores.dune`](./verified_eva_v10_cores.dune) | Dune library `(public_name frama-c.verified_eva_v10_cores)` (`(libraries zarith)`, zero C stubs, zero `Float_shim`) compiling read-only copies of `inout_sign_core_rocq.ml{,i}`, `bitwise_offsm_rocq.ml{,i}`, and `zarith_shim.ml` in `src/verified_eva_v10_cores/` |
| [`./apply_eva_tail_v10_patch.sh`](./apply_eva_tail_v10_patch.sh) | Copies `inout_sign_core_rocq.ml{,i}`, `bitwise_offsm_rocq.ml{,i}`, and `zarith_shim.ml` read-only into `src/verified_eva_v10_cores/`, installs `dune`, and applies all `5` pairwise-disjoint sub-patches (supports `--only <subpatch>`) |
| [`./patches/eva_v10_dune.patch`](./patches/eva_v10_dune.patch) | Adds `frama-c.verified_cores` and `frama-c.verified_eva_v10_cores` to `(libraries ...)` of `frama-c-eva.core` in `plugins/eva/src/dune` (`1` file) |
| [`./patches/builtins_split_watch.patch`](./patches/builtins_split_watch.patch) | Wires `BuiltinsFloat_core` `#107` and `#110` into `plugins/eva/src/domains/cvalue/{builtins_split,builtins_watchpoint}.ml` (`2` files) |
| [`./patches/cvalue_fwd_bwd.patch`](./patches/cvalue_fwd_bwd.patch) | Wires `Cvalue_core` `assume_pointer` and `backward_binop` into `plugins/eva/src/values/{cvalue_forward,cvalue_backward}.ml` (`2` files) |
| [`./patches/inout_domain_v10.patch`](./patches/inout_domain_v10.patch) | Wires `InoutSign_core` `#114`, `#115`, and `#116` into `plugins/eva/src/domains/inout_domain.ml` on top of `eva_gap_v9_patch` `#436` (`1` file) |
| [`./patches/offsm_native_v10.patch`](./patches/offsm_native_v10.patch) | Wires `BitwiseOffsm_core` `#35`, `#36`, `#37`, `#39`, and `#40` into `plugins/eva/src/values/offsm_value.ml` and `plugins/eva/src/domains/offsm_domain.ml` (`2` files) |
| [`./eva_tail_v10_report.py`](./eva_tail_v10_report.py) | Verifies composition/disjointness/hygiene across all `5` sub-patches and `4` cores, replays `5` CLI defect/control pairs + `7` compiled `.cmxs` OCaml API probe defect/control pairs + `1` CLI `-eva-domains bitwise` smoke control, compares `ptests`, aggregates `eva_gap_v9` and `eva_ext` non-regression, and writes [`./eva_tail_v10_dropin_report.json`](./eva_tail_v10_dropin_report.json) |
| [`./run_eva_tail_v10_dropin.sh`](./run_eva_tail_v10_dropin.sh) | Strictly offline (`--network=none`) end-to-end 50-core validation runner inside `framac-dropin-src:local` |
| [`./ptests_classification.json`](./ptests_classification.json) | Generated by [`../../tools/ledger/attribution.py`](../../tools/ledger/attribution.py) from the ablation records: the upstream `ptests` outputs that change at this layer's step, each with its attribution and category ([`../../docs/TEST_ORACLE_ATTRIBUTION.md`](../../docs/TEST_ORACLE_ATTRIBUTION.md)); the report reads it through [`../ptests_allowlist.py`](../ptests_allowlist.py) |
| [`./eva_tail_v10_dropin_report.json`](./eva_tail_v10_dropin_report.json) | Full offline 50-core verification report (`passed: true`, build + install `53.14s`) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Complete live-data Rocq hook traceability matrix, extracted core hygiene audit, and `-eva-secure-flow` / domain-routing design decision |

## Wired Defects & Verification Coverage (`12` Defects + `12` Paired Controls + `1` CLI Smoke Control)

| Case ID | Issue / Tag | Core | Sub-patch | Mode | Target |
| :--- | :---: | :--- | :--- | :---: | :--- |
| `bf-107-split-level-overflow` | `#107` | [`BuiltinsFloat_core`](../../builtins-float-verified/README.md) | `builtins_split_watch` | CLI | `builtins_split.ml` (`Z.Overflow` on split level `>= 2^62`) |
| `bf-110-watch-outside-fatal` | `#110` | [`BuiltinsFloat_core`](../../builtins-float-verified/README.md) | `builtins_split_watch` | CLI | `builtins_watchpoint.ml` (fatal abort exit `4` on non-constant watch) |
| `cvalue-assume-pointer-float` | `cvalue-assume-pointer` | [`Cvalue_core`](../../cvalue-verified/README.md) | `cvalue_fwd_bwd` | `.cmxs` probe | `cvalue_forward.ml` (`assume_pointer({1.0})` returning `` `Unknown {0} ``) |
| `cvalue-backward-binop-float` | `cvalue-backward-binop` | [`Cvalue_core`](../../cvalue-verified/README.md) | `cvalue_fwd_bwd` | `.cmxs` probe | `cvalue_backward.ml` (`Assert_failure` on `Ival.Float` `res_value`) |
| `inout-114-call-args` | `#114` | [`InoutSign_core`](../../inout-sign-verified/README.md) | `inout_domain_v10` | CLI | `inout_domain.ml` (call argument and function-pointer reads dropped) |
| `inout-115-recursive-copies` | `#115` | [`InoutSign_core`](../../inout-sign-verified/README.md) | `inout_domain_v10` | CLI | `inout_domain.ml` (`\copy<l>[n]` leaking into sure outputs) |
| `inout-116-entry-initializers` | `#116` | [`InoutSign_core`](../../inout-sign-verified/README.md) | `inout_domain_v10` | CLI | `inout_domain.ml` (non-constant global initializers recorded in entry inout) |
| `offsm-35-merge-list-neg-rem` | `#35` | [`BitwiseOffsm_core`](../../bitwise-offsm-verified/README.md) | `offsm_native_v10` | `.cmxs` probe | `offsm_value.ml` (`merge_list` negative `Rel` remainder) |
| `offsm-36-read-bit-uninit-zero` | `#36` | [`BitwiseOffsm_core`](../../bitwise-offsm-verified/README.md) | `offsm_native_v10` | `.cmxs` probe | `offsm_value.ml` (`read_bit` mapping uninitialized/escaping to `` `Zero ``) |
| `offsm-37-signed-cast-botvalue` | `#37` | [`BitwiseOffsm_core`](../../bitwise-offsm-verified/README.md) | `offsm_native_v10` | `.cmxs` probe | `offsm_value.ml` (`sign_bit`/`signed_default` synthesizing `BOTVALUE`) |
| `offsm-39-merge-list-mismatch` | `#39` | [`BitwiseOffsm_core`](../../bitwise-offsm-verified/README.md) | `offsm_native_v10` | `.cmxs` probe | `offsm_value.ml` (`merge_list` mismatched-width `Assert_failure`) |
| `offsm-40-domain-store-top-size` | `#40` | [`BitwiseOffsm_core`](../../bitwise-offsm-verified/README.md) | `offsm_native_v10` | `.cmxs` probe | `offsm_domain.ml` (`D.store` `Top`-size `Assert_failure`) |

Plus `1/1` end-to-end CLI bitwise smoke control (`./reproducers/offsm_v10/offsm_bitwise_cli_control.c`, `-eva -eva-domains bitwise`) exercising the patched native `Offsm_value` and `Offsm_domain` paths on both native and patched binaries.

## `-eva-secure-flow` and Track 1 Domain-Routing Decision

Hard-routing `-eva-secure-flow` or aliasing built-in Eva domain names (`taint`, `sign`, `equality`, `symblocs`, `octagon`, `gauges`, `multidim`) to Track 1 dynamically loaded plugins under [`../eva_plugins/build.sh`](../eva_plugins/build.sh) is intentionally **not** performed inside `plugins/eva/src/`:

- In upstream Frama-C (`plugins/eva/src/parameters.ml` `SecureFlow` and `plugins/eva/src/domains/taint_domain.ml` `secure_flow_analysis`), `-eva-secure-flow` enables built-in `Taint_domain` (`-eva-domains taint`) with `"private"` and `"public"` namespaces (already hardened against `Taint_core #48` by `engine_patch`).
- Track 1 verified domain plugins (`verified_taint`, `verified_sign`, `verified_equality`, `verified_symbolic_locs`, `verified_octagon`, `verified_gauges`, `verified_bitwise`, `verified_multidim`) are built separately as `.cmxs` plugins loaded on demand via `-load-module` and live outside `plugins/eva/src/`.
- Hard-aliasing built-in names or `-eva-secure-flow` inside `plugins/eva/src/` would break standalone `frama-c` execution when external `.cmxs` plugins are not loaded and would cause unnecessary `plugins/eva/tests/secure_flow` output churn.
- By contrast, `BitwiseOffsm_core` is statically linked into `frama-c.verified_eva_v10_cores` and wired directly into `offsm_value.ml` / `offsm_domain.ml` via [`./patches/offsm_native_v10.patch`](./patches/offsm_native_v10.patch), giving native `-eva-domains bitwise` verified Rocq execution with zero external plugin dependency.

## Offline Validation Results (50-Core Unified Binary)

All `12` Layer v10 defects, `12` paired controls, `1` CLI `-eva-domains bitwise` smoke control, full `eva_gap_v9_patch` and `eva_ext_patch` non-regression suites, and upstream Eva `ptests` were verified strictly offline inside `framac-dropin-src:local` (`--network=none`) in [`./eva_tail_v10_dropin_report.json`](./eva_tail_v10_dropin_report.json) (50-core rebuild + install in `53.14s`):

- **Composition & hygiene:** `5` pairwise-disjoint sub-patches, `8` files strictly under `plugins/eva/src/`, `26/26` live Rocq symbols verified, all `4` extracted cores `0/0/0/0` hygiene-clean (`0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs; `0` `Float_shim` in `InoutSign_core` and `BitwiseOffsm_core`).
- **Layer v10 replay:** **`12/12` defects reproduced on native**, **`12/12` defects fixed on patched**, **`12/12` paired controls passing**, **`1/1` CLI bitwise smoke control passing**, **`0` crashes**.
- **`eva_gap_v9_patch` non-regression on the 50-core binary:** **`10/10` defects fixed, `10/10` paired controls passing, `0` crashes, `24/24` dynamic Section 3B glue probe passing**.
- **`eva_ext_patch` non-regression on the 50-core binary:** **`67/67` defects fixed, `67/67` paired controls passing, `0` crashes**.
- **Upstream Eva `ptests` (`794` tests total across `7` populated Eva suites):** **`715/794` byte-identical**, **`73` classified `soundness_fix`**, **`6` classified `precision`**, and **`0` unexpected regressions** (`0` new `ptests` diffs introduced by Layer v10):
  - `plugins/eva/tests/value`: `520/554` identical, `31` `soundness_fix`, `3` `precision`, `0` unexpected
  - `plugins/eva/tests/float`: `44/55` identical, `11` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/eva/tests/builtins`: `45/62` identical, `14` `soundness_fix`, `3` `precision`, `0` unexpected
  - `plugins/eva/tests/secure_flow`: `71/76` identical, `5` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/eva/tests/numerors`: `1/2` identical, `1` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/eva/tests/traces`: `3/5` identical, `2` `soundness_fix`, `0` `precision`, `0` unexpected
  - `plugins/eva/tests/mthread`: `31/40` identical, `9` `soundness_fix`, `0` `precision`, `0` unexpected

## Reproducing Offline

Run [`./run_eva_tail_v10_dropin.sh`](./run_eva_tail_v10_dropin.sh) inside an ephemeral `--network=none` `framac-dropin-src:local` container using `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (never `-v` host bind mounts on OneDrive).
