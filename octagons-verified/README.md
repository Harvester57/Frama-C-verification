# Formally Verified `Octagons_core` Prototype (Rocq 9.2 + Flocq 4.2.2 + Upstream CompCert 3.18 Bridge + C99 Relational Oracle)

Isolated formal verification prototype implementing and proving Frama-C's relational octagon abstract domain (`Octagons` / `src/plugins/eva/domains/octagons.ml` — **57 exported operations** across integer congruence intervals `IvalVerified` and IEEE-754 binary64 floating-point intervals `FvalVerified`) in **Rocq 9.2.0** with **zero custom axioms** (`205/205` audited top-level theorems: `57` `Closed under the global context` + `148` `Stdlib.Reals`-only via Flocq `4.2.2`'s real-valued floating-point branches, `0` unexpected axioms), linking directly to upstream **CompCert `3.18`** (`compcert.lib.Integers`, `compcert.lib.Floats`, `compcert.common.Values`) with zero manual CompCert mirrors, extracting directly to native **OCaml 5.5.2** with audited Zarith/Float shims, and validating against live **Frama-C 34.0~beta** (`frama-c -eva -eva-domains octagon` + `Frama_c_kernel`) plus a 4-way `gcc`/`clang` C99 relational ground-truth oracle — with zero modifications to Frama-C itself.

---

## File Index

- **Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 Verification Image:** [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) (`octagons-rocq:local`: identical Track B layers before `LABEL` as [`../offsetmap-verified/docker/Dockerfile.rocq`](../offsetmap-verified/docker/Dockerfile.rocq) — `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `zarith.1.14`, OCaml `5.5.2`, `dune`, `ocamlfind`)
- **Rocq Formalization & Proofs (9,498 LoC, 8 `.v` files):**
  - [`./rocq/dune`](./rocq/dune), [`./rocq/dune-project`](./rocq/dune-project) — isolated dune Rocq theory configuration (`OctagonsVerified`, depending on `Stdlib`, `Flocq`, `compcert`, `IvalVerified`, `FvalVerified`)
  - [`./rocq/OctTypes.v`](./rocq/OctTypes.v) — canonical variable pairs (`var_pair`, `make_pair`), `oct_val` (`OVInt` / `OVFloat`), `diamond`, sparse octagon state (`oct_state`), well-formedness invariants (`wf_oct`), and integer/real concretization (`gamma_oct_int`, `gamma_oct`) (`658` LoC, `25` Lemmas)
  - [`./rocq/OctDiamond.v`](./rocq/OctDiamond.v) — scalar `oct_val` and relational `diamond` constructors, lattice operations (`is_included`, `join`, `narrow`, `widen`), real-sound directed-rounding float addition/subtraction, `diamond_from_intervals`, and `diamond_transitive` (`1,755` LoC, `71` Theorems, `40` Lemmas)
  - [`./rocq/OctLattice.v`](./rocq/OctLattice.v) — sparse octagon state lattice (`oct_top`, `oct_add_diamond` with transitive saturation, `oct_is_included`, `oct_join`, `oct_narrow`, `oct_widen`) and dependency-tracked invalidation (`oct_forget_var`, `oct_kill_zone`, `oct_kill_zones`) (`2,845` LoC, `39` Theorems, `69` Lemmas)
  - [`./rocq/OctTransfer.v`](./rocq/OctTransfer.v) — forward evaluation (`oct_eval_add`, `oct_eval_sub`, `oct_eval_cmp` including `RNe`, `oct_infer_var_interval`), backward guards (`oct_assume_rel`, `oct_assume_cmp`, `oct_reduce_from_intervals`), and assignment transfer functions (`oct_assign_const`, `oct_assign_copy_offset`, `oct_assign_self_shift`, `oct_assign_unknown`, `oct_assign_int_checked`) (`1,878` LoC, `25` Theorems, `33` Lemmas)
  - [`./rocq/OctApi.v`](./rocq/OctApi.v) — unified 57-operation extraction API over clean non-dependent types plus top-level discrete soundness wrappers (`287` LoC, `12` Theorems)
  - [`./rocq/OctCompCertBridge.v`](./rocq/OctCompCertBridge.v) — direct end-to-end upstream CompCert `3.18` (`compcert.lib.Integers`, `compcert.lib.Floats`, `compcert.common.Values`) C99 semantics bridge across 32-bit `Int`, 64-bit `Int64`, IEEE-754 `Float32`/`Float`, and `Values.val` environments (`Vint`/`Vlong`/`Vsingle`/`Vfloat`) with zero manual CompCert mirrors (`1,155` LoC, `50` Theorems, `10` Lemmas)
  - [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) — formal refutations and fixed-spec proofs for all 3 confirmed live Frama-C `34.0~beta` `octagons.ml` defects (`416` LoC, `8` Theorems, `4` Lemmas)
  - [`./rocq/Extract.v`](./rocq/Extract.v) — `Print Assumptions` audit on all `205` top-level theorems + native OCaml/Zarith/Float extraction directives (`504` LoC)
- **Audited Shims, Extracted OCaml & Verification Driver:**
  - [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC), [`./rocq/float_shim.ml`](./rocq/float_shim.ml) (`361` LoC), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (`125` LoC) — byte-identical to [`../fval-verified/rocq/`](../fval-verified/README.md)
  - [`./rocq/extracted/octagons_core_rocq.ml`](./rocq/extracted/octagons_core_rocq.ml) (`2,576` LoC), [`./rocq/extracted/octagons_core_rocq.mli`](./rocq/extracted/octagons_core_rocq.mli) (`655` LoC)
  - [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json)
- **Differential Harness & Real C99 Relational Oracle:**
  - [`./diff/c99_octagons_oracle.c`](./diff/c99_octagons_oracle.c) (`1,322` LoC), [`./diff/diff_probe.ml`](./diff/diff_probe.ml) (`1,945` LoC), [`./diff/run_diff.sh`](./diff/run_diff.sh) (`117` LoC), [`./diff/diff_report.json`](./diff/diff_report.json)
- **Trusted Computing Base Audit & Precision Report:** [`./TCB_AUDIT.md`](./TCB_AUDIT.md)
- **Architecture & Verification Plan:** [`../docs/PLAN_OCTAGONS_VERIFIED.md`](../docs/PLAN_OCTAGONS_VERIFIED.md)
- **Host & Docker Test Suite:** [`./tests/test_octagons_verified.py`](./tests/test_octagons_verified.py)
- **Reference Frama-C Container:** `framac-analysis:latest` (override via `FRAMAC_IMAGE`; Frama-C `34.0~beta`, OCaml `5.5.2`, Zarith `1.14`, GCC `14.2.0`, Clang `19.1.7`)

---

## Scope (57 Exported `OCTAGONS_CORE` Operations)

The extracted [`./rocq/extracted/octagons_core_rocq.ml`](./rocq/extracted/octagons_core_rocq.ml) implements the pure 57-operation `OCTAGONS_CORE` OCaml signature (zero `Obj.magic`, zero `assert false`, zero physical equality `==`, zero mutable references):

- **Canonical Pairs & Scalar `oct_val` (15):** `make_pair`, `ov_top`, `ov_is_top`, `ov_kind`, `ov_singleton_int`, `ov_range_int`, `ov_singleton_float`, `ov_is_included`, `ov_join`, `ov_narrow`, `ov_widen`, `ov_neg`, `ov_add`, `ov_sub`, `ov_apply`
- **Relational `diamond` (11):** `diamond_top`, `diamond_is_top`, `diamond_make`, `diamond_swap`, `diamond_neg`, `diamond_is_included`, `diamond_join`, `diamond_narrow`, `diamond_widen`, `diamond_from_intervals`, `diamond_transitive`
- **Octagon State, Lattice & Invalidation (19):** `oct_top`, `oct_is_top`, `oct_find`, `itv_find`, `rel_find`, `dep_find`, `oct_related_diamonds`, `oct_set_interval`, `oct_narrow_interval`, `oct_set_deps`, `oct_add_diamond`, `oct_add`, `oct_is_included`, `oct_join`, `oct_narrow`, `oct_widen`, `oct_forget_var`, `oct_kill_zone`, `oct_kill_zones`
- **Forward Evaluation, Backward Guards & Assignment Transfers (12):** `oct_eval_add`, `oct_eval_sub`, `oct_eval_cmp`, `oct_infer_var_interval`, `oct_assume_rel`, `oct_assume_cmp`, `oct_reduce_from_intervals`, `oct_assign_const`, `oct_assign_copy_offset`, `oct_assign_self_shift`, `oct_assign_unknown`, `oct_assign_int_checked`

---

## Summary of Verified Results

All metrics below are taken verbatim from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json), produced offline (`--network=none`) inside `octagons-rocq:local` and `framac-analysis:latest`:

| Verification Layer | Result | Key Metric |
| :--- | :--- | :--- |
| **Rocq 9.2.0 Proof Suite** | PASS | `386` proved statements (`205` Theorems + `181` Lemmas) across `9,498` Rocq LoC (`8` `.v` files); clean isolated multi-theory dune build (`IvalVerified` + `FvalVerified` + `OctagonsVerified`) + extraction in `82.74s`; **`0` `Admitted`**, **`0` custom axioms** (`zero_custom_axioms: true`, `zero_axioms_core: true`) |
| **Upstream CompCert `3.18` C99 Bridge** | PASS | `50` bridge theorems + `10` bridge lemmas in [`./rocq/OctCompCertBridge.v`](./rocq/OctCompCertBridge.v) importing upstream `compcert.lib.{Integers,Floats}` & `compcert.common.Values` directly across `Int`, `Int64`, `Float32`, `Float`, and `Values.val` (`Vint`/`Vlong`/`Vsingle`/`Vfloat`), `0` manual mirrors, `0` custom axioms |
| **`Print Assumptions` Axiom Audit** | PASS | `205` top-level theorems audited: **`57` `Closed under the global context`** + **`148` `Stdlib.Reals`-only** (4 standard axioms via Flocq `4.2.2` `OVFloat` branches), `unexpected_axioms: []` |
| **Extraction & Native OCaml 5.5.2 Build** | PASS | `extracted/octagons_core_rocq.ml` (`2,576` LoC) + `.mli` (`655` LoC); **`0` `Obj.magic`**, **`0` `assert false`**, **`0` `==`**, **`0` mutable refs**; compiles cleanly against byte-identical audited `zarith_shim.ml` (`121` LoC, `24` symbols), `float_shim.ml` (`361` LoC, `11` symbols), and `float_shim_stubs.c` (`125` LoC), passing the 57-op `OCTAGONS_CORE` signature & smoke check (`ocaml_compile_ok: true`, `signature_check_ok: true`) |
| **Differential Probe vs. Live Frama-C 34.0~beta** | PASS | `57` ops, `7,443` cases (`0.691s`, `seed=42`, `random_cases=150`): **`Octagons_core` has `0` wf, `0` soundness, `0` crashes**; live Frama-C `34.0~beta` exhibits **`2` soundness failures** (`oct_assign_self_shift`: `1`, `oct_assume_rel`: `1`) and `1` precision defect (`oct_eval_cmp`); `43/57` ops 100% equal (`6,948` equal, `9` `Octagons_core` tighter, `484` Frama-C tighter, `3` incomparable, `2` skipped unsound) |
| **Real C99 `gcc`/`clang` Relational Oracle** | PASS | `25,254` concrete C99 relational records across 11 tags agree bit-for-bit (`cmp`) across `gcc -O2/-O0` and `clang -O2/-O0` (`-std=c99 -Wall -Wextra -Werror`); **`34,126` checks** against `Octagons_core` in `0.047s` with **`0` failures** |

---

## Three Frama-C 34.0~beta `octagons.ml` Bugs Formally Refuted & Fixed

All three live defects in Frama-C `34.0~beta` (`src/plugins/eva/domains/octagons.ml`) — two confirmed **soundness bugs** and one **precision defect** — are formally refuted in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (all `8` refutation and fixed-spec theorems print `Closed under the global context` with zero axioms) and reproduced live against `frama-c -eva -eva-domains octagon` while fixed in `Octagons_core` inside [`./diff/diff_probe.ml`](./diff/diff_probe.ml):

1. **`bug_octagon_self_indirect_sub_delta` (`octagons.ml:1745-1755`, self-indirect assignment soundness bug):**
   - **Defect:** `assign_variable` runs `State.sub_delta` to update relations involving an lvalue `lv` *before* checking `Memory_zone.intersects lvalue_deps.data lvalue_deps.indirect`. On a self-indirect assignment such as `a[a[0]] = a[a[0]] + 1` (with `a = [0, 2, 0, 0]`, `z = 0`), writing `a[0]` mutates the indirect index itself so `a[a[0]]` now denotes `a[1] = 2`, yet Frama-C's `sub_delta` shifts the relation `a[a[0]] - z` from `0` to `1`.
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_self_indirect_sub_delta` and `fixed_self_indirect_satisfies_spec` (forgetting/invalidating via `oct_kill_zones` when data and indirect zones intersect).
   - **Live reproduction (`diff_report.json`):** `frama-c -eva -eva-domains octagon` reports `0` alarms, infers `diff in {1}`, and proves `check(diff == 1)` **VALID** when concrete C99 execution yields `diff == 2`. `Octagons_core` returns `Top` (soundly containing `2`).
2. **`bug_octagon_minuspp_unscaled` (`octagons.ml:446-449`, pointer subtraction scaling soundness bug):**
   - **Defect:** `Rewriting.make_octagons` handles `MinusPP` (`p - q`) by recording the unscaled integer interval `ival` directly as a byte-offset difference between `p` and `q`, without multiplying by `bytesSizeOf (direct_pointed e1.typ)`. For `int *` pointers (`sizeof(int) = 4`), `p - q == 1` is recorded as a `1`-byte difference instead of a `4`-byte difference.
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_minuspp_unscaled`, `fixed_minuspp_scaled_satisfies_spec`, and `fixed_minuspp_witness_includes_20_16` (`p = 20`, `q = 16`, `sizeof(int) = 4` -> byte difference `4 <> 1`).
   - **Live reproduction (`diff_report.json`):** On NULL-based `int *` pointers with `p - q == 1`, `frama-c -eva -eva-domains octagon` marks the reachable branch `(i == 5, j == 4)` as dead code and proves `check(reached == 0)` **VALID** with `0` alarms when concrete C99 yields `reached == 1`. `Octagons_core` preserves `OVal` with `(p = 20, q = 16)` reachable and sound.
3. **`bug_octagon_eval_ne_missing` (`octagons.ml:520-529`, missing `Ne` relational evaluation precision defect):**
   - **Defect:** `Rewriting.evaluate_through_octagons` pattern-matches `Lt | Gt | Le | Ge | Eq` but omits `Ne`. When `y = x + 1` is tracked in the octagon state, Frama-C proves `x == y` is `0` yet leaves `x != y` unknown (`{0; 1}`).
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_eval_ne_missing`, `fixed_eval_ne_satisfies_spec`, and `fixed_eval_ne_witness_minus_one`.
   - **Live reproduction (`diff_report.json`):** On `y = x + 1`, Frama-C `34.0~beta` leaves `ne in {0; 1}` (`check(ne == 1)` unknown), whereas `Octagons_core`'s `oct_eval_cmp RNe` proves `OTrue`.

---

## Reproducible Commands (Windows PowerShell)

Per [`../AGENTS.md`](../AGENTS.md), under Docker Desktop's Docker VMM on Windows OneDrive paths, always run offline (`--network=none`) verification and differential containers using `docker create` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (never `-v` host bind mounts).

### 1. Build the Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 Verification Image (One-Time)

```powershell
docker build -f octagons-verified/docker/Dockerfile.rocq -t octagons-rocq:local octagons-verified
```

### 2. Re-Run Rocq Proofs, `Print Assumptions` Audit & OCaml Extraction (Offline)

```powershell
$cid = docker create --network=none --entrypoint bash octagons-rocq:local -lc `
  "mkdir -p /tmp/work/ival-verified /tmp/work/fval-verified /tmp/work/octagons-verified && cp -r /tmp/src_ival /tmp/work/ival-verified/rocq && cp -r /tmp/src_fval /tmp/work/fval-verified/rocq && cp -r /tmp/src_oct /tmp/work/octagons-verified/rocq && bash /tmp/work/octagons-verified/rocq/verify.sh"
try {
  docker cp ival-verified/rocq "${cid}:/tmp/src_ival"
  docker cp fval-verified/rocq "${cid}:/tmp/src_fval"
  docker cp octagons-verified/rocq "${cid}:/tmp/src_oct"
  docker start -a $cid
  docker cp "${cid}:/tmp/work/octagons-verified/rocq/rocq_report.json" octagons-verified/rocq/rocq_report.json
} finally {
  docker rm -f $cid | Out-Null
}
```

### 3. Re-Run 57-Op Differential Harness + Real C99 `gcc`/`clang` Oracle vs. Live Frama-C (Offline)

```powershell
$cid = docker create --network=none `
  -e "DIFF_OUT=/tmp/diff_report.json" `
  -e "DIFF_SEED=42" `
  -e "DIFF_RANDOM_CASES=150" `
  framac-analysis:latest "bash /tmp/work/diff/run_diff.sh"
try {
  docker cp octagons-verified "${cid}:/tmp/work"
  docker start -a $cid
  docker cp "${cid}:/tmp/diff_report.json" octagons-verified/diff/diff_report.json
} finally {
  docker rm -f $cid | Out-Null
}
```

### 4. Run Host Unit Tests, Linters & Offline Docker Integration Tests

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest octagons-verified/tests -n auto
python -m ruff check octagons-verified/tests
python -m ruff format --check octagons-verified/tests
python -m mypy octagons-verified/tests

# Full Docker integration suite (re-runs offline Rocq verify.sh and live Frama-C diff/run_diff.sh):
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest octagons-verified/tests -n 2
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for the complete Trusted Computing Base audit, symbol-by-symbol shim review, 57-op precision comparison against live Frama-C `34.0~beta`, and 25,254-record C99 `gcc`/`clang` relational oracle audit.
