# Formally Verified `Cvalue_core` Prototype (Rocq 9.2 + Upstream CompCert 3.18 `Values` Bridge + `Offsetmap_core` Composition + C99 Oracle)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** An abstract value is either a top over a set of bases with an origin tag, or a sorted association list from a base identifier to an offset value. An offset value is a finite integer set, a single- or double-precision float interval, or an integer interval with congruence; forward and backward operations are indexed by a type descriptor.
>
> **Central types:** `ival` (inductive type, `4` constructors, [`CvalTypes.v`](./rocq/CvalTypes.v)); `cval` (inductive type, `2` constructors, [`CvalTypes.v`](./rocq/CvalTypes.v)); `base_set` (inductive type, `2` constructors, [`CvalTypes.v`](./rocq/CvalTypes.v)); `ctype` (inductive type, `3` constructors, [`CvalTypes.v`](./rocq/CvalTypes.v)).
>
> **Limits of the model:**
>
> - Bases are integer identifiers; variable names, base kinds and allocation sites are not part of the value type. (`base_id` in [`CvalTypes.v`](./rocq/CvalTypes.v))
> - The origin of an imprecise value is one integer tag; the type does not distinguish kinds of origin. (`origin` in [`CvalTypes.v`](./rocq/CvalTypes.v))
> - The type descriptor has integer, float and pointer cases; struct, union, array and function types have no constructor. (`ctype` in [`CvalTypes.v`](./rocq/CvalTypes.v))
>
> **Operations:** `165` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). In the verified fork, of these operations: `12` class A1, `54` class B, `90` class C; `9` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `1` of the operations that analyses call received the same arguments in every counted call. Analyses also call `10` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-14` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Isolated formal verification prototype implementing and proving Frama-C's unified integer/float/pointer abstract value domain (`Int_set`, unified `Ival`, `Addresses.Bytes`, `Cvalue.V`, `Cvalue_forward`, and `Cvalue_backward` — **106 exported operations**) in **Rocq 9.2.0** with **zero `Admitted`** and **zero custom axioms**, composing directly with [`Ival_core`](../ival-verified/README.md), [`Fval_core`](../fval-verified/README.md), and [`Offsetmap_core`](../offsetmap-verified/README.md) as sibling dune theories, linking directly to upstream **CompCert `3.18`** (`compcert.common.Values`, `compcert.lib.Integers`, `compcert.lib.Floats`, `compcert.lib.IEEE754_extra`, `compcert.common.Memdata`, `compcert.common.Memory`) with zero manual CompCert mirrors, extracting directly to native **OCaml 5.5.2** with audited Zarith and IEEE-754 shims (byte-identical to [`fval-verified/rocq/`](../fval-verified/rocq/)), and validating against live **Frama-C 34.0~beta** plus a real 4-way C99 `gcc`/`clang` ground-truth oracle — with zero modifications to Frama-C itself.

---

## File Index

- **Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 Verification Image:** [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) (`cvalue-rocq:local`; byte-identical `ARG`/`FROM`/`RUN`/`ENV` layers before `LABEL` to [`../offsetmap-verified/docker/Dockerfile.rocq`](../offsetmap-verified/docker/Dockerfile.rocq) for instant Docker layer-cache sharing)
- **Rocq Formalization & Proofs (17,073 LoC, 12 `.v` files, 637 proved statements = 447 Theorems + 190 Lemmas):**
  - [`./rocq/dune`](./rocq/dune), [`./rocq/dune-project`](./rocq/dune-project) — multi-theory dune configuration (`CvalueVerified` depending on `Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified`)
  - [`./rocq/CvalTypes.v`](./rocq/CvalTypes.v) — shared core types (`int_set`, `ival`, `base_id`, `base_set`, `origin`, `cval`, `atruth`, `cscalar`, `cval_conc`), well-formedness, and concretization (`392` LoC, `5` Lemmas)
  - [`./rocq/IntSet.v`](./rocq/IntSet.v) — canonical strictly ascending finite integer sets (`small_cardinal`-parameterized), promotion/demotion to `IvalSpec.ival`, exact pairwise lattice/arithmetic/bitwise operations (`856` LoC, `35` Theorems, `17` Lemmas)
  - [`./rocq/IvalUnified.v`](./rocq/IvalUnified.v) — unified `Ival` (`ISet | IFloat32 | IFloat64 | ITop`), lattice (`is_included`, `join`, `narrow`, `widen`), integer/float transfer delegation, fixed `iv_forward_comp_int` (resolving `int_val.ml:549`), Flocq `IEEE754.Bits` bit-level reinterpretation (`iv_reinterpret_as_float`, `iv_reinterpret_as_int`), and inverse float/int casts (`iv_cast_float_to_int_inverse`, `iv_cast_int_to_float_inverse`) (`3,314` LoC, `93` Theorems, `36` Lemmas)
  - [`./rocq/CvalSpec.v`](./rocq/CvalSpec.v) — `Addresses.Bytes` & `Cvalue.V` canonical sorted-map representation (`CVTop | CVMap`), constructors, predicates, base filters, escaping-local removal, and base replacement (`1,602` LoC, `54` Theorems, `33` Lemmas)
  - [`./rocq/CvalLattice.v`](./rocq/CvalLattice.v) — `Cvalue.V` lattice (`cv_is_included`, `cv_join`, `cv_narrow`, `cv_widen`), `cv_topify_with_origin`, and `Offsetmap_lattice_with_isotropy.S` bit-slice operations (`cv_anisotropic_cast`, `cv_extract_bits`, `cv_shift_bits`, `cv_merge_distinct_bits`, `cv_merge_neutral_element`) (`1,647` LoC, `22` Theorems, `25` Lemmas)
  - [`./rocq/CvalPointerArith.v`](./rocq/CvalPointerArith.v) — pointer and scalar arithmetic (`cv_add_untyped`, `cv_sub_untyped_pointwise`), pointer-preserving `cv_cast_int_to_int`, multiplicative/bitwise/shift ops, integer/float comparisons, and backward comparison/multiplication operators (`1,307` LoC, `42` Theorems, `13` Lemmas)
  - [`./rocq/CvalForwardBackward.v`](./rocq/CvalForwardBackward.v) — `Cvalue_forward` alarm guards (`assume_non_zero`, `assume_bounded`, `assume_not_nan`, `assume_pointer`, `assume_aligned`, `assume_comparable`), forward unop/binop/cast/rewrap/reinterpret, and `Cvalue_backward` unop/binop/cast (including sound overflow-guarded `Mult` and `Shiftlt`) (`3,619` LoC, `61` Theorems, `37` Lemmas)
  - [`./rocq/CvalApi.v`](./rocq/CvalApi.v) — unified 106-operation non-dependent extraction API (`sc_default = 8`) with zero `Obj.magic` / `assert false` (`267` LoC, `8` Theorems, `1` Lemma)
  - [`./rocq/CvalCompCertBridge.v`](./rocq/CvalCompCertBridge.v) — direct upstream CompCert `3.18` `compcert.common.Values` bridge (`Vint`, `Vlong`, `Vsingle`, `Vfloat`, `Vptr`, `Val.*` arithmetic/bitwise/shifts/comparisons/casts/bit-reinterpretation, and alarm guards; zero manual mirrors) (`1,720` LoC, `60` Theorems, `16` Lemmas)
  - [`./rocq/CvalOffsetmapBridge.v`](./rocq/CvalOffsetmapBridge.v) — end-to-end M4 composition bridge proving `cval_or_uninit` satisfies all `OFFSETMAP_VALUE` / `Offsetmap_lattice_with_isotropy.S` laws and scalar embedding homomorphisms across `OffsetmapRead.om_find` and `OffsetmapWrite.om_update` (`826` LoC, `54` Theorems, `7` Lemmas, 100% discrete)
  - [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) — formal refutations + fixed-spec theorems for `int_val.ml:549` and all live Frama-C `34.0~beta` bugs discovered in differential testing (`714` LoC, `18` Theorems, 100% `Closed under the global context`)
  - [`./rocq/Extract.v`](./rocq/Extract.v) — `Print Assumptions` audit on 100% of top-level theorems (`447/447`) + native OCaml/Zarith/Float extraction directives (`809` LoC)
- **Audited Shims, Extracted OCaml & Verification Driver:**
  - [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC), [`./rocq/float_shim.ml`](./rocq/float_shim.ml) (`361` LoC), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (`125` LoC) — byte-identical to [`../fval-verified/rocq/`](../fval-verified/rocq/)
  - [`./rocq/extracted/cvalue_core_rocq.ml`](./rocq/extracted/cvalue_core_rocq.ml) (`9,069` LoC), [`./rocq/extracted/cvalue_core_rocq.mli`](./rocq/extracted/cvalue_core_rocq.mli) (`1,358` LoC)
  - [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json)
- **Differential Harness & Real C99 Oracle:**
  - [`./diff/c99_cvalue_oracle.c`](./diff/c99_cvalue_oracle.c) (`1,415` LoC), [`./diff/diff_probe.ml`](./diff/diff_probe.ml) (`2,068` LoC), [`./diff/run_diff.sh`](./diff/run_diff.sh) (`120` LoC), [`./diff/diff_report.json`](./diff/diff_report.json)
- **Trusted Computing Base Audit & Precision Report:** [`./TCB_AUDIT.md`](./TCB_AUDIT.md)
- **Host & Docker Test Suite:** [`./tests/test_cvalue_verified.py`](./tests/test_cvalue_verified.py)
- **Reference Frama-C Container:** `framac-analysis:latest` (override via `FRAMAC_IMAGE`; Frama-C `34.0~beta`, OCaml `5.5.2`, Zarith `1.14`, GCC `14.2.0`, Clang `19.1.7`)

---

## Scope (106 Exported `CVALUE_CORE` Operations)

The extracted [`./rocq/extracted/cvalue_core_rocq.ml`](./rocq/extracted/cvalue_core_rocq.ml) implements the pure 106-operation `CVALUE_CORE` OCaml surface (zero `Obj.magic`, zero `assert false`, zero physical equality `==`, zero mutable references):

- **Unified `Ival` (43):** `api_iv_bottom`, `api_iv_zero`, `api_iv_one`, `api_iv_top`, `api_iv_inject_singleton`, `api_iv_inject_set`, `api_iv_inject_range`, `api_iv_inject_interval`, `api_iv_inject_float32`, `api_iv_inject_float64`, `api_iv_is_bottom`, `api_iv_is_zero`, `api_iv_is_int`, `api_iv_is_float`, `api_iv_contains_zero`, `api_iv_contains_non_zero`, `api_iv_cardinal_zero_or_one`, `api_iv_project_small_set`, `api_iv_is_included`, `api_iv_join`, `api_iv_narrow`, `api_iv_widen`, `api_iv_add_int`, `api_iv_sub_int`, `api_iv_mul`, `api_iv_div`, `api_iv_c_rem`, `api_iv_cast_int_to_int`, `api_iv_bitwise_and`, `api_iv_bitwise_or`, `api_iv_bitwise_xor`, `api_iv_bitwise_not`, `api_iv_shift_left`, `api_iv_shift_right`, `api_iv_forward_comp_int`, `api_iv_backward_comp_int_left`, `api_iv_backward_mult_int_left`, `api_iv_reinterpret_as_float`, `api_iv_reinterpret_as_int`, `api_iv_cast_float_to_int`, `api_iv_cast_int_to_float`, `api_iv_cast_float_to_int_inverse`, `api_iv_cast_int_to_float_inverse`
- **`Cvalue.V` / `Addresses.Bytes` (48):** `api_cv_bottom`, `api_cv_top`, `api_cv_top_int`, `api_cv_singleton_zero`, `api_cv_inject_int`, `api_cv_inject_ival`, `api_cv_inject_float32`, `api_cv_inject_float64`, `api_cv_inject_ptr`, `api_cv_is_bottom`, `api_cv_is_arithmetic`, `api_cv_is_isotropic`, `api_cv_contains_zero`, `api_cv_contains_non_zero`, `api_cv_cardinal_zero_or_one`, `api_cv_may_reach`, `api_cv_topify_with_origin`, `api_cv_filter_base`, `api_cv_remove_escaping_locals`, `api_cv_replace_base`, `api_cv_is_included`, `api_cv_join`, `api_cv_narrow`, `api_cv_widen`, `api_cv_anisotropic_cast`, `api_cv_extract_bits`, `api_cv_shift_bits`, `api_cv_merge_neutral_element`, `api_cv_merge_distinct_bits`, `api_cv_add_untyped`, `api_cv_sub_untyped_pointwise`, `api_cv_cast_int_to_int`, `api_cv_mul`, `api_cv_div`, `api_cv_c_rem`, `api_cv_shift_left`, `api_cv_shift_right`, `api_cv_bitwise_and`, `api_cv_bitwise_or`, `api_cv_bitwise_xor`, `api_cv_bitwise_not`, `api_cv_forward_comp_int`, `api_cv_backward_comp_int_left`, `api_cv_backward_comp_float32_left_true`, `api_cv_backward_comp_float32_left_false`, `api_cv_backward_comp_float64_left_true`, `api_cv_backward_comp_float64_left_false`, `api_cv_backward_mult_int_left`
- **`Cvalue_forward` & `Cvalue_backward` (15):** `api_assume_non_zero`, `api_assume_bounded`, `api_assume_not_nan`, `api_assume_pointer`, `api_assume_aligned`, `api_assume_comparable`, `api_forward_unop`, `api_forward_binop_int`, `api_forward_binop_float`, `api_forward_cast`, `api_rewrap_integer`, `api_reinterpret`, `api_backward_unop`, `api_backward_binop`, `api_backward_cast`

---

## Summary of Verified Results

All metrics below are taken verbatim from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json), produced offline (`--network=none`) inside `cvalue-rocq:local` and `framac-analysis:latest`:

| Verification Layer | Result | Key Metric |
| :--- | :--- | :--- |
| **Rocq 9.2.0 Proof Suite** | PASS | `637` proved statements (`447` Theorems + `190` Lemmas) across `17,073` Rocq LoC (`12` `.v` files); isolated multi-theory dune build (`IvalVerified` + `FvalVerified` + `OffsetmapVerified` + `CvalueVerified`) in `95.3s`; **`0` `Admitted`**, **`0` custom axioms** (`447/447` audited: `366` `Closed under the global context` + `81` `Stdlib.Reals`-only, `unexpected_axioms: []`) |
| **Upstream CompCert `3.18` `Values` Bridge** | PASS | `60` bridge theorems + `16` bridge lemmas in [`./rocq/CvalCompCertBridge.v`](./rocq/CvalCompCertBridge.v) importing upstream `compcert.common.Values`, `compcert.lib.{Integers,Floats,IEEE754_extra}`, and `compcert.common.{Memdata,Memory}` directly across `Vint`, `Vlong`, `Vsingle`, `Vfloat`, `Vptr`, `0` manual mirrors, `0` custom axioms |
| **End-to-End `Offsetmap_core` Composition Bridge** | PASS | `54` bridge theorems + `7` bridge lemmas in [`./rocq/CvalOffsetmapBridge.v`](./rocq/CvalOffsetmapBridge.v) proving `cval_or_uninit` satisfies all `OFFSETMAP_VALUE` / `Offsetmap_lattice_with_isotropy.S` laws and scalar embedding homomorphisms across `om_find`/`om_update` (100% discrete, `Closed under the global context`) |
| **Extraction & Native OCaml 5.5.2 Build** | PASS | `extracted/cvalue_core_rocq.ml` (`9,069` LoC) + `.mli` (`1,358` LoC); **`0` `Obj.magic`**, **`0` `assert false`**, **`0` `==`**, **`0` mutable refs**; compiles cleanly against byte-identical `fval-verified` shims (`zarith_shim.ml`, `float_shim.ml`, `float_shim_stubs.c`) and passes the full 106-op `CVALUE_CORE` signature & smoke check (`ocaml_compile_ok: true`, `signature_check_ok: true`) |
| **Differential Probe vs. Live Frama-C 34.0~beta** | PASS | `106` ops, `5,991` cases (`0.057s`, `seed=42`, `random_cases=150`): **`Cvalue_core` has `0` wf, `0` soundness, `0` crashes**; Frama-C `34.0~beta` has **`40` soundness failures** (`api_iv_narrow`: `40`) and **`16` fatal crashes** (`api_iv_widen`: `14`, `api_cv_cast_int_to_int`: `1`, `api_cv_bitwise_not`: `1`); `58/106` ops 100% equal (`5,128` equal, `264` `Cvalue_core` tighter, `514` Frama-C tighter, `29` incomparable, `56` skipped unsound) |
| **Real C99 `gcc`/`clang` Ground-Truth Oracle** | PASS | `18,231` concrete C99 records agree bit-for-bit (`cmp`) across `gcc -O2/-O0` and `clang -O2/-O0` (`-std=c99 -Wall -Wextra -Werror`); **`54,618` checks** against `Cvalue_core` in `0.050s` with **`0` failures** |

---

## Live Frama-C 34.0~beta Defects Formally Refuted & Fixed

Differential fuzzing against live Frama-C `34.0~beta` (`Frama_c_kernel.{Ival, Fval, Base, Cvalue}`, `Eva__Cvalue_forward`, `Eva__Cvalue_backward`) reproduced **8 targeted defects** in [`./diff/diff_report.json`](./diff/diff_report.json) plus an additional **`Ival.widen` crash on non-zero int vs. float** (`14` crashes in the `api_iv_widen` sweep), all formally refuted in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (`Closed under the global context`) while handled soundly and without crashes in `Cvalue_core`:

1. **`bug_int_val_forward_comp` (`int_val.ml:549`, precision defect):** `Int_val.forward_comp` checks `intersects i2 i2` instead of `intersects i1 i2`, returning `Unknown`/`Unknown` for `Req`/`Rneq` on disjoint congruences `[0..20],0%2` and `[1..21],1%2`, whereas `Cvalue_core` returns `False`/`True`.
2. **`bug_ival_narrow_zero_neg_zero` (`ival.ml`, lattice soundness defect):** `Ival.narrow {0} {-0.0}` returns `{-0.0}` (violating `is_included (narrow a b) a` since `+0.0` = `0x00000000` and `-0.0` = `0x80000000` are distinct bit patterns; `40` soundness failures across the `api_iv_narrow` sweep), whereas `Cvalue_core` returns `Bottom`.
3. **`bug_cvalue_cast_int_to_float_inverse_int` (`ival.ml:260`, fatal crash):** `Ival.cast_int_to_float_inverse` crashes with `Assert_failure` on integer `Ival.Set {5}`, whereas `Cvalue_core` returns `None`.
4. **`bug_cvalue_merge_distinct_bits_float` (`ival.ml:424`, fatal crash):** `Cvalue.V.merge_distinct_bits` crashes with `Assert_failure` when merging an `Ival.Float ({1.0})` with an integer, whereas `Cvalue_core` returns sound `CVTop({},org=0)`.
5. **`bug_cvalue_cast_int_to_int_float` (`ival.ml:512`, fatal crash):** `Cvalue.V.cast_int_to_int ~size:8 ~signed:false` crashes with `Assert_failure` on `Ival.Float ({1.0})`, whereas `Cvalue_core` returns `{b0:[0..255],0%1}`.
6. **`bug_cvalue_forward_assume_pointer_float` (`cvalue_forward.ml`, soundness/alarm defect):** `Cvalue_forward.assume_pointer({1.0})` returns `Unknown({0})`, spuriously collapsing non-zero float `1.0` (`0x3f800000`) to `NULL`, whereas `Cvalue_core` returns `TFalse`.
7. **`bug_cvalue_forward_binop_int_float` (`ival.ml:424`, fatal crash):** `Cvalue_forward.forward_binop_int` crashes with `Assert_failure` on type-punned `Ival.Float ({1.0})` in `PlusA`/`MinusA`/`Div`, whereas `Cvalue_core` returns sound `CVTop({},org=0)`.
8. **`bug_cvalue_backward_binop_float` (`cvalue_backward.ml:351`, fatal crash):** `Cvalue_backward.backward_binop` crashes with `Assert_failure` on type-punned `Ival.Float` `res_value` in `Eq`/`Ne`/`Lt`/`Le` (and `PlusA`/`MinusA`/`Mod`), whereas `Cvalue_core` returns sound unreduced operands.
9. **`bug_ival_widen_int_float` (`ival.ml:140`, fatal crash across `14` sweep cases):** `Ival.widen` crashes with `Assert_failure` when widening a non-zero integer `Ival` against an `Ival.Float`, whereas `Cvalue_core` returns `None` cleanly.

---

## What Frama-C Links and What the Harness Links

The verified fork links `cvalue_core_rocq.ml`, extracted by [`./rocq/Extract.v`](./rocq/Extract.v) from the Frama-C-facing operations called by `int_val.ml`, `ival.ml`, `cvalue.ml`, `cvalue_forward.ml`, and `cvalue_backward.ml`. The differential harness links `cvalue_diff_rocq.ml`, extracted by [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) under the same directives. [`./rocq/verify.sh`](./rocq/verify.sh) verifies that both drivers use identical extraction directives and that every definition block of `cvalue_core_rocq.{ml,mli}` appears verbatim in `cvalue_diff_rocq.{ml,mli}`.

The remaining native paths in the fork's `Cvalue_core` adapters are named limitations dictated by upstream Frama-C contracts or performance invariants:
- `int_val.ml` (`join`, `narrow`, `widen`) and `ival.ml` (`narrow`): physical-equality (`==`) or structural-equality shortcuts taken before converting to the core representation.
- `cvalue.ml` (`anisotropic_cast`, `diff_if_one`, `forward_comp_int`, `backward_comp_int_left`): the `is_isotropic` fast path in `anisotropic_cast` and upstream weak-base / multi-value cardinality guards (`has_weak_base`, `not (cardinal_zero_or_one ...)`), because `Cvalue_core`'s `cval` value map does not carry Frama-C base weakness flags.
- `ival.ml` (`cardinal`, `cardinal_zero_or_one`, `subdivide`, `intersects`, `narrow`, `sub_int`, `extract_bits`, `cast_float_to_int`, `cast_float_to_int_inverse`, `cast_int_to_float`, `cast_int_to_float_inverse`, `reinterpret_as_float`): `Bottom` and `Int -> Int_val.*` fast paths (where `Int_val.*` itself delegates directly to `Cvalue_core_rocq` using `Int_set.inject_list` without `O(k^2)` list rebuilding), plus untyped `Ival.top`, `Fval.Real` / `Fval.Long_Double` / `Cil_types.FLongDouble`, and exact-integer range guards handled outside the binary32/binary64 `Cvalue_core` float paths.
- `cvalue_forward.ml` (`decode_assume_pointer_null`): pure result decoder calling `Cvalue_core_rocq.map_lookup` on the `TUnknown (CVMap m)` arm.

---

## Reproducible Commands (Windows PowerShell)

All offline Docker runs use `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (avoiding `-v` bind mounts under Docker VMM on OneDrive).

### 1. Build the Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 Image (One-Time)

```powershell
docker build -f cvalue-verified/docker/Dockerfile.rocq -t cvalue-rocq:local cvalue-verified
```

### 2. Run Host Unit Tests, Linters & Offline Docker Integration Tests

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest cvalue-verified/tests -n auto
python -m ruff check cvalue-verified/tests
python -m ruff format --check cvalue-verified/tests
python -m mypy cvalue-verified/tests

# Full offline Docker integration suite (replays rocq/verify.sh in cvalue-rocq:local
# and diff/run_diff.sh in framac-analysis:latest via docker cp):
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest cvalue-verified/tests -n 2
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for the complete Trusted Computing Base audit, symbol-by-symbol `zarith_shim.ml` / `float_shim.ml` / `float_shim_stubs.c` review, 106-op precision breakdown against live Frama-C `34.0~beta`, and real C99 `gcc`/`clang` ground-truth oracle audit.
