# Formally Verified `Ival_core` Prototype (Cameleer vs. Rocq + CompCert Bridge + C99 Oracle)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** An abstract integer value is an interval with optional lower and upper bounds plus a remainder and a modulus, concretized as a set of mathematical integers. Operations take and return such intervals, lifted with an explicit bottom where the result can be empty.
>
> **Central types:** `itv` (record, `4` fields, [`IvalSpec.v`](./rocq/IvalSpec.v)); `or_bottom` (inductive type, `2` constructors, [`IvalSpec.v`](./rocq/IvalSpec.v)).
>
> **Limits of the model:**
>
> - The abstract value is one interval with a congruence; it has no finite-set form and no floating-point form. (`itv` in [`IvalSpec.v`](./rocq/IvalSpec.v))
> - Concretization ranges over mathematical integers; a machine integer width is an explicit argument of the cast operation and not part of the abstract value. (`cast` in [`IvalArith.v`](./rocq/IvalArith.v))
>
> **Operations:** `34` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). In the verified fork, of these operations: `2` class A1, `2` class B, `29` class C; `1` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*).
>
> **Last offline replay:** The proof script passed on `2026-12-15`. The differential script passed on `2026-12-15` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Isolated dual-track formal verification prototype implementing and proving the full Frama-C integer congruence-interval abstract domain (`Int_interval` + core `Ival` backward, bitwise, shift, and bit-extraction transfer functions — **32 exported operations** across Milestone 1 and Milestone 2) with zero modifications to Frama-C itself.

- **Track A (Cameleer + GOSPEL + Why3):** [`./docker/Dockerfile.cameleer`](./docker/Dockerfile.cameleer), [`./cameleer/z_spec.mli`](./cameleer/z_spec.mli), [`./cameleer/ival_core.ml`](./cameleer/ival_core.ml), [`./cameleer/verify.sh`](./cameleer/verify.sh), [`./cameleer/cameleer_report.json`](./cameleer/cameleer_report.json)
- **Track B (Rocq 9.2 + Upstream CompCert 3.18 Bridge + Zarith Extraction):** [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq), [`./rocq/IvalSpec.v`](./rocq/IvalSpec.v), [`./rocq/IvalLattice.v`](./rocq/IvalLattice.v), [`./rocq/IvalArith.v`](./rocq/IvalArith.v), [`./rocq/IvalBackward.v`](./rocq/IvalBackward.v), [`./rocq/IvalBitwise.v`](./rocq/IvalBitwise.v), [`./rocq/IvalExtended.v`](./rocq/IvalExtended.v), [`./rocq/IvalReduce.v`](./rocq/IvalReduce.v), [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v), [`./rocq/IvalCompCertBridge.v`](./rocq/IvalCompCertBridge.v), [`./rocq/Extract.v`](./rocq/Extract.v), [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v), [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), [`./rocq/extracted/ival_core_rocq.ml`](./rocq/extracted/ival_core_rocq.ml), [`./rocq/extracted/ival_diff_rocq.ml`](./rocq/extracted/ival_diff_rocq.ml), [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json)
- **Differential Harness & Real C99 Oracle:** [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/c99_oracle.c`](./diff/c99_oracle.c), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json)
- **Host & Docker Test Suite:** [`./tests/test_ival_verified.py`](./tests/test_ival_verified.py)
- **Detailed Head-to-Head Comparison & TCB Audit:** [`./COMPARISON.md`](./COMPARISON.md)
- **Reference Frama-C Container:** `framac-analysis:latest` (override via `FRAMAC_IMAGE`; Frama-C `34.0~beta`, OCaml `5.5.2`, Zarith `1.14`, GCC `14.2.0`, Clang `19.1.7`)

---

## Scope (32 Exported `IVAL_CORE` Operations)

Both tracks export the exact same pure OCaml + Zarith `IVAL_CORE` signature (zero physical equality `==`, zero mutable state):

- **Milestone 1 — Constructors & Predicates (6):** `top`, `inject_singleton`, `inject_range`, `make`, `mem`, `is_included`
- **Milestone 1 — Lattice Operators (3):** `join`, `narrow`, `widen`
- **Milestone 1 — Forward Arithmetic & Casts (12):** `neg`, `abs`, `add_singleton_int`, `add`, `sub`, `scale`, `mul`, `div` (C99 truncating toward zero), `ediv` (Euclidean, non-negative remainder for all nonzero divisors), `c_rem` (C99 remainder), `complement_under` (under-approximation), `cast` (signed/unsigned two's-complement truncation for `size >= 1`)
- **Milestone 1 — Comparisons & Backward Operators (3):** `forward_comp`, `backward_comp_left`, `backward_mult_int_left`
- **Milestone 2 — Bitwise, Shift & Bit-Extraction Operators (8):** `bitwise_signed_not` (`-x - 1`), `bitwise_unsigned_not` (`cast size false (-x - 1)`), `bitwise_and`, `bitwise_or`, `bitwise_xor`, `shift_left` (filters negative shifts, OOM-safe cap), `shift_right` (arithmetic shift right `floor(x / 2^y)`), `extract_bits` (`(x >> start) mod 2^(stop - start + 1)`)
- **Wave 1 Track B Extensions (13 additional exports, 45 total; with `diff_if_one`, 46 in the harness module `ival_diff_rocq.ml{,i}`):** `wf_bool`, `make_or_bottom`, `cardinal`, `cardinal_zero_or_one`, `intersects`, `link` (gap-checked under-approx union), `add_under`, `scale_div`, `scale_div_under`, `scale_rem`, `subdivide`, `reduce_sign`, `reduce_bit`

---

## What Frama-C Links and What the Harness Links

Two extraction commands share one set of directives:

- [`./rocq/Extract.v`](./rocq/Extract.v) extracts `ival_core_rocq.ml{,i}`, the module the fork links: the 34 operations that `int_interval.ml` and `ival.ml` call (`dropin-integration/kernel_v11_patch`), including `diff_if_one`, which `Int_interval.diff_if_one` calls. It holds the axiom audit (`Print Assumptions`).
- [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) extracts `ival_diff_rocq.ml{,i}`, the module the differential harness links: those 34 and the 12 operations no Frama-C file calls (`make`, `sub`, `forward_comp`, `backward_comp_left`, the five bitwise operations, `shift_left`, `shift_right`, `extract_bits`). It states no theorem.

[`./rocq/verify.sh`](./rocq/verify.sh) checks that both files state the same extraction directives, that every definition of `ival_core_rocq.{ml,mli}` appears verbatim in `ival_diff_rocq.{ml,mli}` (so the harness runs the code Frama-C links), and the signatures of both modules.

**Conversions.** `int_interval.ml` keeps Frama-C's record `{min; max; rem; modu}` (its `Datatype`, hashing and `-save`/`-load` representation) and converts to and from the core's `itv` by copying the four fields. [`./diff/diff_probe.ml`](./diff/diff_probe.ml) checks both round trips on grid, random and computed values (`conversion_round_trips` in [`./diff/diff_report.json`](./diff/diff_report.json)); the core side is checked with `wf_bool`, whose relation to the well-formedness predicate is `wf_bool_iff` in [`./rocq/IvalExtended.v`](./rocq/IvalExtended.v). No Rocq statement relates Frama-C's record to `itv`: Frama-C's types are outside the model, and the round trips are the evidence for the conversion.

**Native paths that remain (named limitations).**

- `Int_val` operations do not reach these operations: the verified tail of `int_val.ml` sends every `Int_val` operation to `Cvalue_core_rocq` (`cvalue-verified`). The `Int_interval` functions that call `Ival_core_rocq` (`add`, `mul`, `join`, `cast`, ...) remain the interface of `int_interval.ml`, called by the reproducer probes of `dropin-integration/kernel_patch` and `dropin-integration/kernel_v11_patch`; the native `Int_val` bodies that the tail shadowed are deleted.
- `Ival.backward_mult_int_left` calls the core, but its Eva caller (`_backward_mult` in `cvalue_backward.ml`) is unused upstream, so no analysis reaches it.
- `Int_interval.make` and `check` stop with `Kernel.fatal` on an ill-formed interval, as upstream does; that branch computes no value.
- Some results are built by Frama-C code beside the core's: `Int_interval.widen` returns its second argument when both arguments are equal, before calling the core; `Ival.backward_mult_int_left` answers `` `Value None `` (no reduction) when `right` has no bound, without calling the core; and the core's `Bottom` and `Value` are rewrapped as Frama-C's `` `Bottom `` and `` `Value ``.
- Small sets keep Frama-C's `Int_set.t` representation: `int_val.ml` reads them with the native accessors of `int_set.ml` (`min`, `max`, `cardinal`, `fold`, the constants), and the operations on them go through `Cvalue_core_rocq`.

---

## Summary of Verified Results

| Verification Layer | Result | Key Metric |
| :--- | :--- | :--- |
| **Track A (Cameleer + GOSPEL + Why3)** | PASS | `245/245` goals, `1,643/1,643` split VCs proved (`Alt-Ergo`: 1,146, `CVC5`: 497); `3/3` negative witnesses rejected across Alt-Ergo, CVC5, and Z3; `ocamlopt` clean on OCaml 4.14.5 & 5.5.2 |
| **Track B (Rocq 9.2 + Upstream CompCert 3.18)** | PASS | `367` proved statements (`174` Theorems + `193` Lemmas), `0` `Admitted`, **`174/174` `Print Assumptions` `Closed under the global context`** (`zero_axioms: true`); `9/9` formal refutations; `68` upstream `coq-compcert 3.18` bridge theorems across 8/16/32/64 bits (arithmetic + casts + bitwise + shifts + scale_div/scale_rem + reduce_sign/reduce_bit) |
| **Differential Probe vs. Live Frama-C 34.0~beta** | PASS | `32` ops, `20,641` cases (`0.490s`): `0` wf/soundness/crash failures on Track A & Track B; `100%` Track A/B parity across all 24 Milestone 1 ops + `bitwise_signed_not`/`bitwise_unsigned_not`/`extract_bits`; Frama-C 34.0~beta fails on `243` cases exclusively across the 3 known upstream bugs |
| **Real C99 `gcc`/`clang` Ground-Truth Oracle** | PASS | `44,679` concrete C99 executions across `int8_t`..`uint64_t` (arithmetic, casts, comparisons, `&`, `|`, `^`, `~`, `<<`, `>>`, bit extraction); `gcc 14.2.0` (`-O2`/`-O0`) and `clang 19.1.7` (`-O2`/`-O0`) agree bit-for-bit; `110,746` singleton + enclosing-interval checks per track, **`0` failures** on Track A and Track B |

### Three Frama-C 34.0~beta Soundness Bugs Caught & Fixed

1. **`Int_interval.complement_under`** (unclamped bounds): On `complement_under 0 255 {-2}`, Frama-C 34.0~beta returns `[-1..255]` (out-of-range `-1 < 0`). Track A rejects `bug_complement_under.ml`, Track B formally proves `~ sound_complement_under buggy_complement_under`, and both verified implementations return `[0..255]`.
2. **`Int_interval.c_rem`** (checks only `max2 = 0`): On `c_rem [1..10] [-10..0]`, Frama-C 34.0~beta returns `Bottom` despite `1 % (-3) = 1`. Track A rejects `bug_c_rem.ml`, Track B formally proves `~ sound_c_rem buggy_c_rem`, and both verified implementations return `[0..9]`.
3. **`Ival.backward_mult_int_left`** (passes `+1` instead of `-1` when `right` straddles `0`): On `backward_mult_int_left right=[-10..10] result=[1..10]`, Frama-C 34.0~beta returns `Some [0..10]`, dropping `x = -1` (`(-1) * (-1) = 1`). Track A rejects `bug_backward_mult.ml`, Track B formally proves `~ sound_backward_mult_int_left buggy_backward_mult_int_left`, and both verified implementations return `Some [-10..10]`.

### Additional Upstream `Int_interval` Defects Caught & Refuted in Wave 1 (Track B)

4. **`Int_interval.reduce_sign`** (`int_interval.ml:788-803`, inverted `all_positives`/`all_negatives` fast-path guards):
   - On `reduce_sign [1..10] true` (sign bit 1, `x < 0`), returns `` `Value [1..10] `` instead of `` `Bottom `` (`refute_buggy_reduce_sign`).
   - On `reduce_sign [-10..-1] false` (sign bit 0, `x >= 0`), returns `` `Value [-10..-1] `` instead of `` `Bottom `` (`refute_buggy_reduce_sign_neg_false`).
   - On `reduce_sign [-10..0] false`, returns `` `Value [-10..0] `` instead of `` `Value [0..0] `` (`refute_buggy_reduce_sign_zero_false`).
   - On `reduce_sign [-10..-5] true`, expands the interval to `` `Value [-10..-1] `` (and `reduce_sign [5..10] false` expands to `` `Value [0..10] ``), violating subset soundness (`refute_buggy_reduce_sign_expands`).
5. **`Int_interval.link`** (`int_interval.ml:213-223`, missing gap check in under-approximation of union): On disjoint `t1 = [0..10], 0%1` and `t2 = [20..30], 0%1`, returns `[0..30], 0%1`, fabricating `15` outside `gamma t1 \/ gamma t2` (`refute_buggy_link`). The verified `link` checks `no_gap_bound` in both directions before merging.
6. **`Int_interval.subdivide`** (`int_interval.ml:779-786`, missing `min < max` check): On singleton `[5..5], 0%1`, produces `([5..5], [6..5])` with inverted bounds `min > max` (`refute_buggy_subdivide`). The verified `subdivide` returns `None` on singletons and unbounded intervals.

---

## Reproducible Commands (Windows PowerShell)

### 1. Build Verification Images (One-Time)

```powershell
docker build -f ival-verified/docker/Dockerfile.cameleer -t ival-cameleer:local ival-verified
docker build -f ival-verified/docker/Dockerfile.rocq -t ival-rocq:local ival-verified
```

### 2. Re-Run Track A (Cameleer + GOSPEL + Why3, Offline)

```powershell
docker run --rm --network=none -e WHY3_WORKERS=6 `
  -v "${PWD}/ival-verified/cameleer:/work" `
  ival-cameleer:local "bash /work/verify.sh"
```

### 3. Re-Run Track B (Rocq 9.2 + Upstream CompCert 3.18 Bridge + Extraction, Offline)

```powershell
docker run --rm --network=none `
  -v "${PWD}/ival-verified/rocq:/work" `
  --entrypoint bash ival-rocq:local -lc "cd /work && bash verify.sh"
```

### 4. Run Combined 32-Op Differential Harness + Real C99 `gcc`/`clang` Oracle Against Live Frama-C

```powershell
docker run --rm --network=none `
  -v "${PWD}/ival-verified:/workspace" `
  framac-analysis:latest "bash /workspace/diff/run_diff.sh"
```

### 5. Run Host Unit Tests, Linters, and Docker Integration Tests

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest ival-verified/tests -n auto
python -m ruff check ival-verified/tests
python -m ruff format --check ival-verified/tests
python -m mypy ival-verified/tests

# Full Docker integration suite (re-runs Cameleer, Rocq, and live Frama-C diff + C99 oracle):
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest ival-verified/tests -n 3
```

See [`./COMPARISON.md`](./COMPARISON.md) for the full side-by-side comparison of Milestone 1 + Milestone 2 proof effort, verification speed, bitwise/shift precision vs. Frama-C 34.0~beta, TCB audit, CompCert C99 bridge coverage, and production recommendation.
