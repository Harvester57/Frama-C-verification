# Formally Verified `Fval_core` Prototype (Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 + C99 IEEE-754 Oracle)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** An abstract float value is either NaN alone, or an interval between two floating-point bounds with a flag saying whether NaN is also included. Values are indexed by a precision selector, and concrete floats are Flocq binary floats with one NaN.
>
> **Central types:** `fval` (inductive type, `2` constructors, [`FvalSpec.v`](./rocq/FvalSpec.v)); `fprec` (inductive type, `2` constructors, [`FvalFloat.v`](./rocq/FvalFloat.v)); `flt` (definition, [`FvalFloat.v`](./rocq/FvalFloat.v)).
>
> **Limits of the model:**
>
> - The precision selector has a single-precision case and a double-precision case; extended and real precisions are outside the model. ([`FvalApi.v`](./rocq/FvalApi.v))
> - Concrete floats have one NaN; NaN sign and payload are not modelled. (`flt` in [`FvalFloat.v`](./rocq/FvalFloat.v))
> - Forward addition, subtraction, multiplication, division and square root are stated against concrete operations rounding to nearest-even; no other rounding mode is considered for them. (`add_sound` in [`FvalArith.v`](./rocq/FvalArith.v))
> - The exported operation list has no exponential, logarithm, power or trigonometric function. ([`Extract.v`](./rocq/Extract.v))
>
> **Operations:** `54` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). In the verified fork, of these operations: `20` class A1, `19` class B, `14` class C; `1` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). Analyses also call `1` function of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-14` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Isolated formal verification prototype implementing and proving Frama-C's IEEE-754 floating-point interval abstract domain (`Float_interval` / `Fval` — **54 exported operations** across `Single` / IEEE-754 binary32 and `Double` / IEEE-754 binary64) in **Rocq 9.2.0 + Flocq 4.2.2 + upstream CompCert 3.18**, extracting directly to native **OCaml 5.5.2** with audited Zarith and C99 directed-rounding shims, and validating against live **Frama-C 34.0~beta** plus a real C99 `gcc`/`clang` ground-truth oracle — with zero modifications to Frama-C itself.

---

## File Index

- **Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 Verification Image:** [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) (`fval-rocq:local`: Rocq `9.2.0`, `coq-core 9.2.0`, `rocq-stdlib 9.2.0`, Flocq `4.2.2`, `coq-compcert 3.18`, OCaml `5.5.2`, Zarith `1.14`, `dune`, `ocamlfind`)
- **Rocq Formalization & Proofs (12,469 LoC, 12 `.v` files):**
  - [`./rocq/dune`](./rocq/dune), [`./rocq/dune-project`](./rocq/dune-project) — isolated dune Rocq theory configuration
  - [`./rocq/FvalFloat.v`](./rocq/FvalFloat.v) — Flocq `BinarySingleNaN` wrapper, total order, signed-zero/infinity/NaN predicates, `next`/`prev`, directed-rounding arithmetic, integral rounding, float-to-float and integer-to-float conversions (`2,823` LoC, `39` Theorems, `96` Lemmas)
  - [`./rocq/FvalSpec.v`](./rocq/FvalSpec.v) — `fval` representation (`FNaN | FItv lo hi has_nan`), well-formedness `wf`, concretization `gamma`, constructors, and predicates (`638` LoC, `32` Theorems, `1` Lemma)
  - [`./rocq/FvalLattice.v`](./rocq/FvalLattice.v) — `is_included`, `join`, `narrow`, and threshold-hint `widen` (`445` LoC, `9` Theorems, `8` Lemmas)
  - [`./rocq/FvalArith.v`](./rocq/FvalArith.v) — unary (`neg`, `abs`, `sqrt`, `floor`, `ceil`, `trunc`, `round`) and binary (`add`, `sub`, `mul`, `div`) forward transfer functions (`1,420` LoC, `22` Theorems, `19` Lemmas)
  - [`./rocq/FvalBackward.v`](./rocq/FvalBackward.v) — IEEE-754 comparisons (`forward_comp`, `backward_comp_left_true`, `backward_comp_left_false`), predicate backward operators (`backward_is_finite`, `backward_is_infinite`, `backward_is_nan`), and `backward_add`/`backward_sub` (`1,951` LoC, `15` Theorems, `43` Lemmas)
  - [`./rocq/FvalCast.v`](./rocq/FvalCast.v) — `forward_cast`, `backward_cast` (identity, Single->Double, Double->Single), `cast_int_to_float`, and `cast_float_to_int` (`768` LoC, `22` Theorems, `6` Lemmas)
  - [`./rocq/FvalExt.v`](./rocq/FvalExt.v) — `is_singleton`, `has_greater_min_bound`, `has_smaller_max_bound`, Frama-C-exact `flt_next_frama`/`flt_prev_frama` (infinities unchanged), `widen_hints` (binary64 hints rounded DN/UP for `Single`), and exact-covering `fval_subdivide` (`830` LoC, `27` Theorems, `4` Lemmas)
  - [`./rocq/FvalBits.v`](./rocq/FvalBits.v) — exact signed two's-complement IEEE-754 bit-pattern decomposition `bits_of_float32_list` and `bits_of_float64_list` with well-formedness, pairwise disjointness, and exact Flocq `Bits` biconditional soundness (`906` LoC, `6` Theorems, `10` Lemmas)
  - [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) — formal refutations of all 4 Frama-C `34.0~beta` float bugs including `Fc_float.of_integer` binary64->binary32 double rounding (`662` LoC, `12` Theorems, `11` Lemmas)
  - [`./rocq/FvalApi.v`](./rocq/FvalApi.v) — unified 54-operation `FVAL_CORE` extraction API over `fprec = Single | Double` (`336` LoC, `4` Theorems)
  - [`./rocq/FvalCompCertBridge.v`](./rocq/FvalCompCertBridge.v) — end-to-end upstream `coq-compcert 3.18` (`compcert.lib.Floats` & `compcert.lib.IEEE754_extra`) C99 floating-point soundness bridge + `B2BSN` homomorphisms for both `Float` (binary64) and `Float32` (binary32): arithmetic (including `sqrt`), comparisons, backward add/sub, precision casts, C99 §6.3.1.4 integer conversions, `Float.to_bits`/`Float32.to_bits` bit-range decomposition, and `subdivide` (`1,155` LoC, `54` Theorems, `51` Lemmas)
  - [`./rocq/Extract.v`](./rocq/Extract.v) — `Print Assumptions` audit on all `203` top-level theorems + OCaml/Zarith/`Float_shim` extraction directives; extracts the module Frama-C links
  - [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) — the same directives; extracts the module the differential harness links (no theorem)
- **Audited Shims, Extracted OCaml & Verification Driver:**
  - [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC), [`./rocq/float_shim.ml`](./rocq/float_shim.ml) (`361` LoC), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (`125` LoC)
  - [`./rocq/extracted/fval_core_rocq.ml`](./rocq/extracted/fval_core_rocq.ml), [`./rocq/extracted/fval_core_rocq.mli`](./rocq/extracted/fval_core_rocq.mli) (what Frama-C links)
  - [`./rocq/extracted/fval_diff_rocq.ml`](./rocq/extracted/fval_diff_rocq.ml), [`./rocq/extracted/fval_diff_rocq.mli`](./rocq/extracted/fval_diff_rocq.mli) (what the differential harness links)
  - [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json)
- **Differential Harness & Real C99 IEEE-754 Oracle:**
  - [`./diff/c99_float_oracle.c`](./diff/c99_float_oracle.c) (`586` LoC), [`./diff/diff_probe.ml`](./diff/diff_probe.ml) (`2,494` LoC), [`./diff/run_diff.sh`](./diff/run_diff.sh) (`117` LoC), [`./diff/diff_report.json`](./diff/diff_report.json)
- **Trusted Computing Base Audit & Precision Report:** [`./TCB_AUDIT.md`](./TCB_AUDIT.md)
- **Host & Docker Test Suite:** [`./tests/test_fval_verified.py`](./tests/test_fval_verified.py)
- **Reference Frama-C Container:** `framac-analysis:latest` (override via `FRAMAC_IMAGE`; Frama-C `34.0~beta`, OCaml `5.5.2`, Zarith `1.14`, GCC `14.2.0`, Clang `19.1.7`)

---

## Scope (54 Exported `FVAL_CORE` Operations)

The extracted [`./rocq/extracted/fval_diff_rocq.ml`](./rocq/extracted/fval_diff_rocq.ml) implements the pure 54-operation `FVAL_CORE` OCaml signature over `fprec = Single | Double` and `fval = FNaN | FItv of float * float * bool` (zero `Obj.magic`, zero `assert false`, zero physical equality `==`, zero mutable references):

- **Lattice, Constructors & Predicates (22):** `nan`, `pos_infinity`, `neg_infinity`, `singleton`, `inject`, `top`, `top_finite`, `is_included`, `join`, `narrow`, `widen`, `is_finite`, `is_infinite`, `is_not_nan`, `is_negative`, `contains_a_zero`, `contains_pos_zero`, `contains_neg_zero`, `contains_non_zero`, `contains_pos_infinity`, `contains_neg_infinity`, `contains_nan`
- **Forward Arithmetic & Unary Operations (11):** `neg`, `abs`, `add`, `sub`, `mul`, `div`, `sqrt`, `floor`, `ceil`, `trunc`, `round`
- **Comparisons & Backward Operations (8):** `forward_comp`, `backward_comp_left_true`, `backward_comp_left_false`, `backward_is_finite`, `backward_is_infinite`, `backward_is_nan`, `backward_add`, `backward_sub`
- **Floating-Point & Integer Casts (4):** `forward_cast`, `backward_cast`, `cast_int_to_float`, `cast_float_to_int`
- **Track 2 Closure Extensions (9):** `is_singleton`, `has_greater_min_bound`, `has_smaller_max_bound`, `next_float_frama`, `prev_float_frama`, `widen_hints`, `subdivide`, `bits_of_float32_list`, `bits_of_float64_list`

**Explicit precision scope boundary:** All 4 `(src, dst)` pairs over `{Single, Double}` are covered in `forward_cast` (`forward_cast_id`, `forward_cast_s2d`, `forward_cast_d2s`) and `backward_cast`. Frama-C's `Long_Double` (architecture-dependent x87/quad) and `Real` (unbounded mathematical reals) precisions remain outside the IEEE-754 binary32/binary64 scope and intentionally fall back to native Frama-C at the OCaml adapter boundary.


---

## What Frama-C Links and What the Harness Links

Two extraction commands share one set of directives:

- [`./rocq/Extract.v`](./rocq/Extract.v) extracts `fval_core_rocq.ml{,i}`, the module the fork links: the 55 operations that `float_interval.ml`, `fval.ml` and `ival.ml` call (`dropin-integration/kernel_v11_patch`). They include `forward_cast_d2s`, `forward_cast_id`, `default_prec` and `default_emax`, which `Fc_verified.forward_cast` applies, and leave out the three operations of the 54 that no Frama-C file calls: `widen` (Frama-C calls `widen_hints`), `forward_cast` (Frama-C calls the two casts above) and `cast_float_to_int` (`ival.ml` sends it to `Cvalue_core_rocq`). It holds the axiom audit (`Print Assumptions`).
- [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) extracts `fval_diff_rocq.ml{,i}`, the module the differential harness links: all 58. It states no theorem.

[`./rocq/verify.sh`](./rocq/verify.sh) checks that both files state the same extraction directives, that every definition of `fval_core_rocq.{ml,mli}` appears verbatim in `fval_diff_rocq.{ml,mli}`, and the signatures of both modules.

**Conversions.** `Fc_verified` in `float_interval.ml` keeps Frama-C's `FRange.t` (its `Datatype`, hashing and `-save`/`-load` representation) and converts by copying constructors: `FRange.Itv (b, e, n)` and `FItv (b, e, n)`, `FRange.NaN` and `FNaN`. [`./diff/diff_probe.ml`](./diff/diff_probe.ml) checks both round trips through `Fval.inject` and `Fval.min_and_max`, which build and read the same constructors, on grid, random and computed values (`conversion_round_trips` in [`./diff/diff_report.json`](./diff/diff_report.json)). No Rocq statement relates `FRange.t` to `fval`: Frama-C's types are outside the model, and the round trips are the evidence for the conversion.

**Native paths that remain (named limitations).**

- `Long_Double` and `Real`: `Fc_verified.with_prec` calls `Fc_native` for these precisions (the core models binary32 and binary64 only), `add`, `sub`, `mul` and `div` reach the same fallback through `binop`, which takes the native and verified functions as arguments, and `forward_cast` and `backward_cast` through their own match on the precisions. In `fval.ml`, `next_float` and `prev_float` return their argument for these precisions, and `Fval.top` is the `Real` top.
- `inject` and `singleton` of `Fc_verified`, and `check_representability` in `fval.ml`, stop with `Kernel.fatal` on bounds that are not a float interval of the precision, as upstream does; those branches compute no value.
- `subdivide` has no native fallback: like `Fc_native.subdivide`, it is defined on binary32 and binary64 only.
- `ival.ml` sends its float cases (`cast_int_to_float`, `cast_float_to_int`, subdivision and cardinality of float values) to `Cvalue_core_rocq`; the `Fval_core_rocq` operations behind them are reached from `Fval` only.

---

## Summary of Verified Results

All metrics below are taken verbatim from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json), produced offline (`--network=none`) inside `fval-rocq:local` and `framac-analysis:latest`:

| Verification Layer | Result | Key Metric |
| :--- | :--- | :--- |
| **Rocq 9.2.0 + Flocq 4.2.2 Proof Suite** | PASS | `491` proved statements (`242` Theorems + `249` Lemmas) across `12,469` Rocq LoC (`12` `.v` files); clean isolated dune build + extraction in `62.125s`; **`0` `Admitted`**, **`0` custom axioms** (`zero_custom_axioms: true`) |
| **Upstream CompCert `3.18` `Floats` C99 Bridge** | PASS | `54` bridge theorems + `51` `B2BSN` homomorphism lemmas in [`./rocq/FvalCompCertBridge.v`](./rocq/FvalCompCertBridge.v) directly against upstream `compcert.lib.Floats` & `compcert.lib.IEEE754_extra` (`Float` binary64 and `Float32` binary32 over Flocq `IEEE754.Binary`: `18` `Closed under the global context`, `36` `Stdlib.Reals`-only, `0` custom axioms) |
| **`Print Assumptions` Axiom Audit** | PASS | `203` top-level theorems audited: **`113` `Closed under the global context`** (`95` core discrete + `18` discrete CompCert bridge theorems) + **`90` Flocq `Stdlib.Reals`-only** (`54` core + `36` Flocq-backed CompCert bridge theorems; 4 standard axioms only), `unexpected_axioms: []` |
| **Extraction & Native OCaml 5.5.2 Build** | PASS | `extracted/fval_core_rocq.ml` (`2,366` LoC) + `.mli` (`392` LoC); **`0` `Obj.magic`** (`zero_obj_magic: true`), **`0` `assert false`**; compiles cleanly with C99 `float_shim_stubs.c` (`-Wall -Wextra -Werror -frounding-math`) and passes full 54-op `FVAL_CORE` signature & smoke check (`ocaml_compile_ok: true`, `signature_check_ok: true`) |
| **Differential Probe vs. Live Frama-C 34.0~beta** | PASS | `45` ops, `20,537` cases (`0.206s`, `seed=42`, `random_cases=150`): **`Fval_core` has `0` wf, `0` soundness, `0` crashes**; Frama-C `34.0~beta` has `9` soundness failures (`backward_cast`) and `30` fatal crashes (`backward_add`: `16`, `backward_sub`: `14`); `41/45` ops 100% equal (`19,722` equal, `750` `Fval_core` tighter, `26` Frama-C tighter, `0` incomparable, `39` skipped unsound) |
| **Real C99 `gcc`/`clang` Ground-Truth Oracle** | PASS | `33,877` concrete C99 IEEE-754 records agree bit-for-bit (`cmp`) across `gcc -O2/-O0 -frounding-math` and `clang -O2/-O0` (`-std=c99 -Wall -Wextra -Werror -lm`); **`119,644` checks** against `Fval_core` in `0.043s` with **`0` failures** |

---

## Four Frama-C 34.0~beta Float Bugs Formally Refuted & Fixed

All four upstream defects in Frama-C `34.0~beta` (`float_interval.ml` / `fc_float.ml`) are formally refuted in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) and fixed in `Fval_core`:

1. **`bug_fval_backward_cast` (`float_interval.ml:1100-1101`, unsoundness — drops `-inf` and `+inf`):**
   - **Defect:** On `backward_cast ~src:Double ~dst:Single`, Frama-C unconditionally computes `next_float(conv_s2d(prev_float(lo)))` and `prev_float(conv_s2d(next_float(hi)))`. When `lo = -inf` or `hi = +inf`, `next_float(-inf) = -DBL_MAX` and `prev_float(+inf) = +DBL_MAX`, silently dropping `±inf` from the pre-image even though `(float)(-inf) = -inf` and `(float)(+inf) = +inf`.
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_backward_cast_d2s` (for `-inf`), `NegativeWitnesses.refute_buggy_backward_cast_d2s_pos_inf` (for `+inf`), and `refute_buggy_backward_cast_d2s_flocq`; fix proved in `fixed_backward_cast_d2s_satisfies_spec`.
   - **Live reproduction (`diff_report.json`):** On `backward_cast Double->Single [-inf..+inf]`, Frama-C `34.0~beta` returns `[-1.7976931348623157e+308 .. 1.7976931348623157e+308]` (`9` soundness failures across the sweep), whereas `Fval_core` returns `[-inf .. +inf]`.
2. **`bug_fval_backward_add` (`float_interval.ml:798-805`, fatal crash / ill-formed `NaN` bound):**
   - **Defect:** When `result` is finite (`[-DBL_MAX .. 1.0]`) and one operand contains `-inf` (`left = {-inf}`, `right = [1.0 .. 2.0]`), Frama-C computes `bres' = prev_ieee(-DBL_MAX) = -inf` and then `b = sub_up (-inf) (-inf) = -nan`, passing `[-nan .. +inf]` to the interval constructor and crashing with `AbortFatal: Invalid bounds for float interval: -nan .. inf`.
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_backward_add` (axiom-free) and `refute_buggy_backward_add_flocq`; fix proved in `fixed_backward_add_satisfies_spec` (narrows `other` with `top_finite` before directed-rounding subtraction).
   - **Live reproduction (`diff_report.json`):** Frama-C `34.0~beta` crashes on `16` `backward_add` cases; `Fval_core` returns `Bottom` cleanly (`0` crashes).
3. **`bug_fval_backward_sub` (`float_interval.ml:814-817`, fatal crash via negated `backward_add`):**
   - **Defect:** `backward_sub` negates `right = {+inf}` to `{-inf}` and delegates to `backward_add` on `left = [1.0 .. 2.0]`, `result = [-DBL_MAX .. 1.0]`, triggering the exact same `(-inf) - (-inf) = -nan` crash (`AbortFatal: Invalid bounds for float interval: -nan .. inf`).
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_backward_sub` (axiom-free) and `refute_buggy_backward_sub_flocq`; fix proved in `fixed_backward_sub_satisfies_spec`.
   - **Live reproduction (`diff_report.json`):** Frama-C `34.0~beta` crashes on `14` `backward_sub` cases; `Fval_core` returns `Bottom` cleanly (`0` crashes).
4. **`bug_fval_cast_int_to_float_double_round` (`fc_float.ml:54-56`, unsoundness — binary64 -> binary32 double rounding, GitHub issue #440):**
   - **Defect:** `Fc_float.of_integer` calls `Z.to_float` (rounding to binary64) and then `round_to_single_precision` (rounding to binary32). On `z = 9007200865353727` (`2^53 + 3 * 2^29 - 1`, fits in `int64_t`), `Z.to_float` rounds up to midpoint `9007200865353728`, which then rounds up again to `9007201402224640.0f` (`0x5a000002`), excluding the exact C99 binary32 value `9007200328482816.0f` (`0x5a000001`).
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_double_round_int_to_single`; exact single-rounding fix proved in `NegativeWitnesses.fixed_cast_int_to_float_single_exact` (backed by `Float_shim.f_of_Z` / `binary_normalize_z`).

---

## Reproducible Commands (Windows PowerShell)

### 1. Build the Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 Verification Image (One-Time)

```powershell
docker build -f fval-verified/docker/Dockerfile.rocq -t fval-rocq:local fval-verified
```

### 2. Re-Run Rocq Proofs, `Print Assumptions` Audit & OCaml Extraction (Offline)

```powershell
docker run --rm --network=none `
  -v "${PWD}/fval-verified/rocq:/work" `
  --entrypoint bash fval-rocq:local -lc "cd /work && bash verify.sh"
```

### 3. Re-Run 45-Op Differential Harness + Real C99 `gcc`/`clang` Oracle vs. Live Frama-C (Offline)

```powershell
docker run --rm --network=none `
  -v "${PWD}/fval-verified:/workspace" `
  framac-analysis:latest "bash /workspace/diff/run_diff.sh"
```

### 4. Run Host Unit Tests, Linters, Docs Check, Text Guardrails & Docker Integration Tests

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest fval-verified/tests -n auto
python -m ruff check fval-verified/tests
python -m ruff format --check fval-verified/tests
python -m mypy fval-verified/tests

# Full Docker integration suite (re-runs offline Rocq verify.sh and live Frama-C diff/run_diff.sh):
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest fval-verified/tests -n 2
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for the complete Trusted Computing Base audit, symbol-by-symbol shim review, 45-op precision comparison against live Frama-C `34.0~beta`, and real C99 `gcc`/`clang` ground-truth oracle audit.
