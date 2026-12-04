# Formally Verified `Fval_core` Prototype (Rocq 9.3 + Flocq 4.2.2 + C99 IEEE-754 Oracle)

Isolated formal verification prototype implementing and proving Frama-C's IEEE-754 floating-point interval abstract domain (`Float_interval` / `Fval` — **45 exported operations** across `Single` / IEEE-754 binary32 and `Double` / IEEE-754 binary64) in **Rocq 9.3.0 + Flocq 4.2.2**, extracting directly to native **OCaml 5.5.2** with audited Zarith and C99 directed-rounding shims, and validating against live **Frama-C 34.0~beta** plus a real C99 `gcc`/`clang` ground-truth oracle — with zero modifications to Frama-C itself.

---

## File Index

- **Rocq 9.3 + Flocq 4.2.2 Verification Image:** [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) (`fval-rocq:local`: Rocq `9.3.0`, `rocq-stdlib 9.2.0`, Flocq `4.2.2`, OCaml `5.5.2`, Zarith `1.14`, `dune`, `ocamlfind`)
- **Rocq Formalization & Proofs (11,036 LoC, 11 `.v` files):**
  - [`./rocq/dune`](./rocq/dune), [`./rocq/dune-project`](./rocq/dune-project) — isolated dune Rocq theory configuration
  - [`./rocq/FvalFloat.v`](./rocq/FvalFloat.v) — Flocq `BinarySingleNaN` wrapper, total order, signed-zero/infinity/NaN predicates, `next`/`prev`, directed-rounding arithmetic, integral rounding, float-to-float and integer-to-float conversions (`2,823` LoC, `39` Theorems, `96` Lemmas)
  - [`./rocq/FvalSpec.v`](./rocq/FvalSpec.v) — `fval` representation (`FNaN | FItv lo hi has_nan`), well-formedness `wf`, concretization `gamma`, constructors, and predicates (`638` LoC, `32` Theorems, `1` Lemma)
  - [`./rocq/FvalLattice.v`](./rocq/FvalLattice.v) — `is_included`, `join`, `narrow`, and threshold-hint `widen` (`445` LoC, `9` Theorems, `8` Lemmas)
  - [`./rocq/FvalArith.v`](./rocq/FvalArith.v) — unary (`neg`, `abs`, `sqrt`, `floor`, `ceil`, `trunc`, `round`) and binary (`add`, `sub`, `mul`, `div`) forward transfer functions (`1,420` LoC, `22` Theorems, `19` Lemmas)
  - [`./rocq/FvalBackward.v`](./rocq/FvalBackward.v) — IEEE-754 comparisons (`forward_comp`, `backward_comp_left_true`, `backward_comp_left_false`), predicate backward operators (`backward_is_finite`, `backward_is_infinite`, `backward_is_nan`), and `backward_add`/`backward_sub` (`1,951` LoC, `15` Theorems, `43` Lemmas)
  - [`./rocq/FvalCast.v`](./rocq/FvalCast.v) — `forward_cast`, `backward_cast` (identity, Single->Double, Double->Single), `cast_int_to_float`, and `cast_float_to_int` (`768` LoC, `22` Theorems, `6` Lemmas)
  - [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) — formal refutations of all 3 Frama-C `34.0~beta` float bugs (`571` LoC, `10` Theorems, `10` Lemmas)
  - [`./rocq/FvalApi.v`](./rocq/FvalApi.v) — unified 45-operation `FVAL_CORE` extraction API over `fprec = Single | Double` (`285` LoC, `4` Theorems)
  - [`./rocq/CompCertFloatsSpec.v`](./rocq/CompCertFloatsSpec.v) — faithful mirror of CompCert `3.17` `lib/Floats.v` & `lib/IEEE754_extra.v` over payload-bearing Flocq `IEEE754.Binary` (`Float` binary64 + `Float32` binary32), `Int`/`Int64` conversions, and `B2BSN` abstraction homomorphism lemmas (`1,023` LoC, `63` Lemmas)
  - [`./rocq/FvalCompCertBridge.v`](./rocq/FvalCompCertBridge.v) — end-to-end CompCert `3.17` C99 floating-point soundness bridge for both `Float` (binary64) and `Float32` (binary32): arithmetic, comparisons, backward add/sub, precision casts, and C99 §6.3.1.4 integer conversions (`624` LoC, `46` Theorems)
  - [`./rocq/Extract.v`](./rocq/Extract.v) — `Print Assumptions` audit on all `160` top-level theorems + OCaml/Zarith/`Float_shim` extraction directives (`488` LoC)
- **Audited Shims, Extracted OCaml & Verification Driver:**
  - [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC), [`./rocq/float_shim.ml`](./rocq/float_shim.ml) (`361` LoC), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (`125` LoC)
  - [`./rocq/extracted/fval_core_rocq.ml`](./rocq/extracted/fval_core_rocq.ml) (`1,605` LoC), [`./rocq/extracted/fval_core_rocq.mli`](./rocq/extracted/fval_core_rocq.mli) (`325` LoC)
  - [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json)
- **Differential Harness & Real C99 IEEE-754 Oracle:**
  - [`./diff/c99_float_oracle.c`](./diff/c99_float_oracle.c) (`586` LoC), [`./diff/diff_probe.ml`](./diff/diff_probe.ml) (`2,494` LoC), [`./diff/run_diff.sh`](./diff/run_diff.sh) (`117` LoC), [`./diff/diff_report.json`](./diff/diff_report.json)
- **Trusted Computing Base Audit & Precision Report:** [`./TCB_AUDIT.md`](./TCB_AUDIT.md)
- **Host & Docker Test Suite:** [`./tests/test_fval_verified.py`](./tests/test_fval_verified.py)
- **Reference Frama-C Container:** `framac-analysis:latest` (override via `FRAMAC_IMAGE`; Frama-C `34.0~beta`, OCaml `5.5.2`, Zarith `1.14`, GCC `14.2.0`, Clang `19.1.7`)

---

## Scope (45 Exported `FVAL_CORE` Operations)

The extracted [`./rocq/extracted/fval_core_rocq.ml`](./rocq/extracted/fval_core_rocq.ml) implements the pure 45-operation `FVAL_CORE` OCaml signature over `fprec = Single | Double` and `fval = FNaN | FItv of float * float * bool` (zero `Obj.magic`, zero `assert false`, zero physical equality `==`, zero mutable references):

- **Lattice, Constructors & Predicates (22):** `nan`, `pos_infinity`, `neg_infinity`, `singleton`, `inject`, `top`, `top_finite`, `is_included`, `join`, `narrow`, `widen`, `is_finite`, `is_infinite`, `is_not_nan`, `is_negative`, `contains_a_zero`, `contains_pos_zero`, `contains_neg_zero`, `contains_non_zero`, `contains_pos_infinity`, `contains_neg_infinity`, `contains_nan`
- **Forward Arithmetic & Unary Operations (11):** `neg`, `abs`, `add`, `sub`, `mul`, `div`, `sqrt`, `floor`, `ceil`, `trunc`, `round`
- **Comparisons & Backward Operations (8):** `forward_comp`, `backward_comp_left_true`, `backward_comp_left_false`, `backward_is_finite`, `backward_is_infinite`, `backward_is_nan`, `backward_add`, `backward_sub`
- **Floating-Point & Integer Casts (4):** `forward_cast`, `backward_cast`, `cast_int_to_float`, `cast_float_to_int`

---

## Summary of Verified Results

All metrics below are taken verbatim from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json), produced offline (`--network=none`) inside `fval-rocq:local` and `framac-analysis:latest`:

| Verification Layer | Result | Key Metric |
| :--- | :--- | :--- |
| **Rocq 9.3.0 + Flocq 4.2.2 Proof Suite** | PASS | `445` proved statements (`199` Theorems + `246` Lemmas) across `11,036` Rocq LoC (`11` `.v` files); clean isolated dune build + extraction in `48.489s`; **`0` `Admitted`**, **`0` custom axioms** (`zero_custom_axioms: true`) |
| **CompCert `3.17` `Floats` C99 Semantics Bridge** | PASS | `46` bridge theorems in [`./rocq/FvalCompCertBridge.v`](./rocq/FvalCompCertBridge.v) + `63` spec/homomorphism lemmas in [`./rocq/CompCertFloatsSpec.v`](./rocq/CompCertFloatsSpec.v) covering both `Float` (binary64) and `Float32` (binary32) over payload-bearing Flocq `IEEE754.Binary` (`18` `Closed under the global context`, `28` `Stdlib.Reals`-only, `0` custom axioms) |
| **`Print Assumptions` Axiom Audit** | PASS | `160` top-level theorems audited: **`92` `Closed under the global context`** (`74` core discrete + `18` discrete CompCert bridge theorems) + **`68` Flocq `Stdlib.Reals`-only** (`40` core + `28` Flocq-backed CompCert bridge theorems; 4 standard axioms only), `unexpected_axioms: []` |
| **Extraction & Native OCaml 5.5.2 Build** | PASS | `extracted/fval_core_rocq.ml` (`1,605` LoC) + `.mli` (`325` LoC); **`0` `Obj.magic`** (`zero_obj_magic: true`), **`0` `assert false`**; compiles cleanly with C99 `float_shim_stubs.c` (`-Wall -Wextra -Werror -frounding-math`) and passes full 45-op `FVAL_CORE` signature & smoke check (`ocaml_compile_ok: true`, `signature_check_ok: true`) |
| **Differential Probe vs. Live Frama-C 34.0~beta** | PASS | `45` ops, `20,537` cases (`0.206s`, `seed=42`, `random_cases=150`): **`Fval_core` has `0` wf, `0` soundness, `0` crashes**; Frama-C `34.0~beta` has `9` soundness failures (`backward_cast`) and `30` fatal crashes (`backward_add`: `16`, `backward_sub`: `14`); `41/45` ops 100% equal (`19,722` equal, `750` `Fval_core` tighter, `26` Frama-C tighter, `0` incomparable, `39` skipped unsound) |
| **Real C99 `gcc`/`clang` Ground-Truth Oracle** | PASS | `33,877` concrete C99 IEEE-754 records agree bit-for-bit (`cmp`) across `gcc -O2/-O0 -frounding-math` and `clang -O2/-O0` (`-std=c99 -Wall -Wextra -Werror -lm`); **`119,644` checks** against `Fval_core` in `0.043s` with **`0` failures** |

---

## Three Frama-C 34.0~beta Float Bugs Formally Refuted & Fixed

All three upstream defects in Frama-C `34.0~beta` (`float_interval.ml`) are formally refuted in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (each core refutation prints `Closed under the global context` with zero axioms) and reproduced live against `Frama_c_kernel.Fval` while fixed in `Fval_core` inside [`./diff/diff_probe.ml`](./diff/diff_probe.ml):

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

---

## Reproducible Commands (Windows PowerShell)

### 1. Build the Rocq 9.3 + Flocq 4.2.2 Verification Image (One-Time)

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
