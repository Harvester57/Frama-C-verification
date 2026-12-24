# `Gauges_core`: Formally Verified Model of the Eva Gauges Domain

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** The state maps a base identifier to a value made of one base and one integer interval with congruence, and keeps a list of enclosing loops, each with either an exact iteration count or bounds on the count plus bounds on the per-iteration increment of each base. Transfer functions read an expression tree whose nodes carry a scalar type and an optional value supplied by the caller.
>
> **Central types:** `gval` (record, `2` fields, [`GaugesTypes.v`](./rocq/GaugesTypes.v)); `iter_info` (inductive type, `2` constructors, [`GaugesTypes.v`](./rocq/GaugesTypes.v)); `gstate` (record, `2` fields, [`GaugesTypes.v`](./rocq/GaugesTypes.v)); `gexp` (inductive type, `5` constructors, [`GaugesTransfer.v`](./rocq/GaugesTransfer.v)).
>
> **Limits of the model:**
>
> - A tracked value is one base with one integer interval; floats and values spanning several bases are not representable. (`gval` in [`GaugesTypes.v`](./rocq/GaugesTypes.v))
> - The abstract and the concrete state bind a whole base to one value; cells at offsets inside a base are not tracked separately. (`gcstate` in [`GaugesTypes.v`](./rocq/GaugesTypes.v))
> - The expression tree translates addition, subtraction, multiplication, pointer-plus-integer, pointer-minus-integer, negation and casts; every other expression form is a leaf carrying a caller-supplied value. (`gexp` in [`GaugesTransfer.v`](./rocq/GaugesTransfer.v))
> - Scalar types are an integer with width and signedness, a pointer, or other; float and aggregate types fall in the other case. (`gtyp` in [`GaugesTransfer.v`](./rocq/GaugesTransfer.v))
>
> **Operations:** `35` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). In the verified fork, of these operations: `27` class A2, `1` class C; `7` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `1` of the operations that analyses call received the same arguments in every counted call. Analyses also call `6` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-19`. The differential script passed on `2026-12-18` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

`Gauges_core` is a Rocq `9.2.0` model of the "gauges" abstract domain of Frama-C `34.0~beta` Eva (`src/plugins/eva/domains/gauges/gauges_domain.ml`, `1,282` lines), which tracks variables as affine functions of the iteration counters of the enclosing loops. The model is proved sound, extracted to OCaml `5.5.2`, bridged to upstream CompCert `3.18` `Clight` / `ClightBigstep` on a fragment, and compared with live Frama-C and with a four-way `gcc` / `clang` C99 oracle. It is the eighth verified domain of this repository and follows the unified Track B stack of [`../AGENTS.md`](../AGENTS.md).

The proof and differential figures below come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (written by [`./rocq/verify.sh`](./rocq/verify.sh)) and from [`./diff/diff_report.json`](./diff/diff_report.json) (written by [`./diff/run_diff.sh`](./diff/run_diff.sh)); [`./tests/test_gauges_verified.py`](./tests/test_gauges_verified.py) checks the headline figures against both reports (not every cell of the precision table).

---

## File Index

| File | Role |
| :--- | :--- |
| [`./rocq/GaugesTypes.v`](./rocq/GaugesTypes.v) | Types (`gbounds`, `gval`, `gauge`, `iter_info`, `gstate`), concretization, primitive definitions |
| [`./rocq/GaugesBounds.v`](./rocq/GaugesBounds.v) | Soundness of bounds, values, gauges, state accessors and the map operations |
| [`./rocq/GaugesLattice.v`](./rocq/GaugesLattice.v) | `enter_loop`, `inc`, `leave_loop`, `join`, `is_included`, `widen`, `narrow`, `kill_bases` |
| [`./rocq/GaugesTransfer.v`](./rocq/GaugesTransfer.v) | Expression translation with overflow and cast guards, assignment, `assume`, `backward_loop`, call entry |
| [`./rocq/GaugesCexp.v`](./rocq/GaugesCexp.v) | Canonicalized absorbing-top state (`gstate_ext`), checked loop-stack entry/exit/increment guards, `Base.Variable` rejection, and `gauge_cexp` lowering/assignment |
| [`./rocq/GaugesApi.v`](./rocq/GaugesApi.v) | The 130 exported `api_*` operations (including 15 `HptmapVerified` `*_hc` hooks and `pset` helpers) and their soundness theorems |
| [`./rocq/GaugesCompCertBridge.v`](./rocq/GaugesCompCertBridge.v) | Bridge to `compcert.lib.Integers`, `compcert.common.Values`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 10 catalogued upstream behaviours with refutation, fixed and companion theorems |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for every theorem, extraction directives, extraction of the 35 values Frama-C names (`gauges_core_rocq`) |
| [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) | The same directives, extraction of `gauges_diff_rocq`, which the differential harness links: 131 roots, the 130 operations it runs and `GaugesTypes.base_null`, so every root of `Extract.v` is one of them |
| [`./rocq/extracted/gauges_core_rocq.ml`](./rocq/extracted/gauges_core_rocq.ml), [`./rocq/extracted/gauges_core_rocq.mli`](./rocq/extracted/gauges_core_rocq.mli) | Committed extraction of `Extract.v`, the module Frama-C links (`2,784` and `799` lines) |
| [`./rocq/extracted/gauges_diff_rocq.ml`](./rocq/extracted/gauges_diff_rocq.ml), [`./rocq/extracted/gauges_diff_rocq.mli`](./rocq/extracted/gauges_diff_rocq.mli) | Committed extraction of `ExtractDiff.v`, the module the differential harness links (`3,499` and `1,088` lines) |
| [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) | Zarith shim, byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) |
| [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json) | Six-gate offline verification and its report |
| [`./diff/c99_gauges_oracle.c`](./diff/c99_gauges_oracle.c) | C99 oracle: `143` programs |
| [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json) | Live differential probe (Parts A to E) and its report |
| [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) | Image `gauges-rocq:local` (the layers before `LABEL` are those of the `Engine_core` image) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base audit |
| [`../docs/PLAN_GAUGES_VERIFIED.md`](../docs/PLAN_GAUGES_VERIFIED.md) | Plan as shipped, deviations and results |

There are 10 `.v` files: 8 proof files, `Extract.v` and `ExtractDiff.v`.

---

## Scope: 130 API Operations

[`./rocq/GaugesApi.v`](./rocq/GaugesApi.v) exports 130 `api_*` values. [`./rocq/Extract.v`](./rocq/Extract.v) extracts the 35 values that Frama-C names (`dropin-integration/eva_plugins/verified_gauges/verified_gauges.ml`: 34 of these operations and `GaugesTypes.base_null`, extracted as `base_null0`) to `gauges_core_rocq`; [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) extracts 131 roots to `gauges_diff_rocq` under the same directives: all 130 operations, which the differential harness runs, and `GaugesTypes.base_null`, so every root of `Extract.v` is a root of `ExtractDiff.v`. Every definition of `gauges_core_rocq` appears verbatim in `gauges_diff_rocq` (gate 4 of `verify.sh`).

| Group | Count | Content |
| :--- | ---: | :--- |
| Bounds | 24 | `gb_make` to `gb_backward_nb`: constructors, equality, inclusion, `gb_delta`, join, narrowing, widening, addition, negation, multiplication, conversions to and from intervals, the two rounding divisions |
| Values | 10 | Base plus `IvalVerified` congruence interval: constructors, accessors, `gv_add`, `gv_neg`, `gv_scale`, `gv_shift`, `gv_project_int` |
| Gauges | 9 | Constant part plus one coefficient per loop: constructor, accessors, negation, multiplication, addition, subtraction |
| States and accessors | 13 | `iter_precise`, `iter_multiple`, `state_make`, `empty`, `top`, `find_value`, `coeffs_of`, `extract_gauge`, `eval_gauge`, `store_gauge`, `kill_base` and accessors |
| Configuration, expressions, destinations, transfer | 26 | Constructors of the configuration, types, expressions and destinations; `fits_in_type`, `translate_exp`, `assign`, `kill_list`, `eval_var`, `backward_loop`, `assume`, `bind_arg`, `start_call`; four of the six `_upstream` variants |
| Lattice and loop lifecycle | 10 | `enter_loop`, `inc`, `leave_loop`, `join`, `is_included`, `widen`, `narrow`, `kill_bases`; the two other `_upstream` variants |
| Checked adapter core (`GaugesCexp`) | 18 | `api_gauges_ext_{top,empty}`, `api_gauges_canon_state`, `api_gauges_{is_included,join,widen,narrow,enter_loop,leave_loop,inc,kill_bases,eval_var,assume,start_call,gv_make}_checked`, `api_gauges_top_preserve_loops`, `api_gauges_{translate,assign}_cexp` |
| `HptmapVerified` parametric `*_hc` & `pset` API | 15 | `api_mk_gauges_hc_hooks`, `api_gv_eqb`, `api_mc_{cardinal,to_list}`, `api_ps_{empty,of_list_hc}`, `api_gauges_{is_included,join,widen,inc,leave_loop,kill_bases,kill_pset,start_call}_checked_hc`, `api_gauges_assign_cexp_hc` |
| Adapter decisions | 5 | `api_gauges_{join,widen}_fast_hc`, `api_gauges_assume_list`, `api_gauges_assign_cexp_after_assume_hc`, `api_gauges_eval_opt_var` |

Six of the 130 are `_upstream` variants (`api_fits_in_type_upstream`, `api_gauge_from_state_upstream`, `api_translate_exp_upstream`, `api_assign_upstream`, `api_join_upstream`, `api_widen_upstream`). They are faithful transcriptions of the upstream code, exported so that the probe can run them next to the verified operations. They are not verified operations: `api_join_upstream_unsound` and `api_widen_upstream_unsound` prove two of them unsound, and the negative witnesses refute the translation, the assignment and the gauge extraction (`api_fits_in_type_upstream` only through the translation that calls it).

---

## Semantics and Design Decisions

- **Types follow the source.** A loop of the stack is `PreciseIteration n` or `MultipleIterations nb coeffs`; a state is a map from bases to values plus the loop stack, innermost loop first.
- **Values.** A `gval` is one `CvalueVerified` base (`0` is NULL, that is, an integer) and one non-empty `IvalVerified` congruence interval. Small integer sets are not kept.
- **Maps.** Base-to-value maps (`map_val`) and loop-coefficient maps (`map_coeffs`) are backed by canonical `HptmapVerified` Patricia trees (`ptree`), with `pset` support for `O(1)` subtree-skipping `kill_pset` and parametric `fast_eq`/`intern` hooks (`gauges_hc_hooks`). Canonicality (`wf_ptree_canonical`) ensures observationally equal maps are structurally equal and that every `*_hc` operation under `wf_gauges_hc_hooks` equals its default counterpart.
- **Concretization.** A concrete state is an environment plus one counter per enclosing loop. A tracked variable is its constant part plus one displacement per loop; the displacement `d` of a loop with counter `lam` and coefficient `[m, M]` satisfies `lam * m <= d <= lam * M` and is zero when `lam = 0` (`in_scaled`). It is not `d = k * lam` for a single `k`.
- **Totality.** The `assert false` and exception paths of the source return options in the model: `g_store_gauge`, `g_inc`, `g_leave_loop`, `g_join` and `g_widen` return `None`, and `g_is_included` returns `false`, where the source asserts or raises.
- **Pointer assumptions.** `GaugesTransfer.v` states three assumptions on which the pointer cases rest: (A1) an offset into a variable never overflows; (A2) arithmetic on a pointer built from an absolute address wraps at the width of a pointer and raises no alarm; (A3) a pointer cast to a narrower integer type is an unknown integer.
- **Composition.** The dune stanza lists the five sibling theories `HptmapVerified`, `IvalVerified`, `FvalVerified`, `OffsetmapVerified` and `CvalueVerified`; the `.v` files import `HptmapVerified`, `IvalVerified` and `CvalueVerified` directly. There is no float shim: the domain is integer-only.

### Sound fallbacks

- A join or widening of two states whose loop stacks differ returns `None` (upstream: the exception `MessyJoin`, caught by `join` which then returns its empty state).
- An assignment whose gauge cannot be stored forgets the destination (`g_assign` is total).
- An expression outside the translated fragment, a failed range check, or a pointer cast to a narrower integer makes the translation give up; the destination is then forgotten.

---

## What the Theorems Claim (and Do Not Claim)

**Claimed.**

- Soundness with respect to the concretization for every verified operation: `GaugesLattice.g_join_sound_l` / `g_join_sound_r`, `g_widen_sound_l` / `g_widen_sound_r`, `g_is_included_sound`, `g_narrow_sound`, `g_enter_loop_sound`, `g_inc_sound`, `g_leave_loop_sound`, `g_kill_bases_sound`; `GaugesTransfer.g_translate_exp_sound`, `g_assign_sound`, `g_eval_var_sound`, `g_backward_loop_sound`, `g_assume_sound`, `g_start_call_sound`; and the 16 `api_*_sound` theorems of `GaugesApi.v`.
- Preservation of well-formedness (`*_wf`) and of the distinctness of loop identifiers (`*_nodup`).
- On the CompCert side: value-level agreement of 32-bit and 64-bit `+`, `-`, `*`, unary minus and integer casts with `Int` / `Int64` (`bridge_int_*`, `bridge_long_*`, `bridge_cast_int_int_sound`); soundness of the translation of a Clight expression (`bridge_translate_exp_sound`); and soundness of `Sset`, `Sskip`, `Sbreak`, `Scontinue`, `Ssequence`, `Sifthenelse` and counted `Sloop` statements, stated through the predicate `bridge_stmt_sound`, which quantifies over `ClightBigstep.exec_stmt` executions, or directly over `exec_stmt` (`bridge_stmt_*`, `bridge_sloop_exit`, `bridge_sloop_sound`, `bridge_counted_body_sound`), with two worked loops: a 32-bit `x = 7 + 3 * lam` with exit interval `[7 .. 307]` (`bridge_example_a_sound`) and a 64-bit `1000 - 5 * lam` with exit interval `[-24999999000 .. 1000]` (`bridge_example_b_sound`).

**Not claimed.**

- Nothing is proved about Frama-C's own OCaml code; the model is a transcription, compared with it by testing only.
- No completeness, no optimality, no convergence of widening.
- The bridge covers Clight temporaries holding integers: `Etempvar`, integer constants, `Oadd`, `Osub`, `Omul`, `Oneg` at `int` and `long`, and casts between 8, 16, 32 and 64-bit integers. Every other expression is an opaque leaf. Pointer arithmetic is not bridged (CompCert's `Ptrofs.add` wraps, which contradicts assumption A1). Memory-resident variables, calls, `switch`, `goto` and floats are not covered. There is no nested-loop instance.
- The bridge is big-step: it speaks of terminating executions only, and nothing is claimed for `Out_return`.
- The conclusions of the two examples are conditional on the temporary holding an integer at exit (`Vint` for example a, `Vlong` for example b).
- That a loop is not entered again before it is left (needed by `g_backward_loop_sound`) is an assumption about the caller, not a theorem.

---

## Summary of Verified Results

| Item | Value |
| :--- | :--- |
| `verify.sh` | 6/6 gates: `source_hygiene`, `clean_build`, `assumption_audit`, `extraction_hygiene`, `ocaml_compile_and_smoke`, `negative_witnesses_and_report` |
| Proved statements | `694`: `384` Theorems + `310` Lemmas, `0` `Admitted`, `0` axioms of our own |
| `Print Assumptions` | `384` theorems audited: `357` closed under the global context, `10` with the 4 standard `Stdlib.Reals` axioms only, `17` with those and CompCert's `Events.external_functions_sem` / `Events.inline_assembly_sem`; `unexpected_axioms: []` |
| Rocq size | `13,128` lines in 10 `.v` files |
| CompCert bridge | `73` theorems + `42` lemmas (`46` closed, `10` Reals-only, `17` with the two `Events` parameters) |
| Negative witnesses | 10 entries, `42` theorems, all closed: 2 `bug`, 5 `design`, 3 `precond`, 0 `cand` |
| Extraction | `gauges_core_rocq` (what Frama-C links): the 35 roots of `Extract.v`, `2,784`-line `.ml`, `799`-line `.mli`; `gauges_diff_rocq` (what the differential harness links): the 131 roots of `ExtractDiff.v` (the 130 `api_*` values and `GaugesTypes.base_null`), `3,499`-line `.ml`, `1,088`-line `.mli`; the same `114` directives, every block of the first module verbatim in the second; no `Obj.magic`, `assert false`, physical equality, mutable reference or float primitive; identical to the committed files |
| C99 oracle | `143` programs, `20,433` records, byte-identical across `gcc -O2`, `gcc -O0`, `clang -O2`, `clang -O0` |
| Live gauges domain, oracle programs | `634` program points; 4 option sets of `6,477` checks each, `25,908` checks, `0` failures |
| Live gauges domain, snippets | `150` snippets in 16 families, `53,255` concrete records, `2,039` program points; 14 option sets, `149,512` checks with the gauges domain and `149,512` in the control runs without it, `0` failures |
| Extracted code as an Eva domain | `77,581` checks for the verified operations and `77,581` for the upstream variants, 8 configurations each, `0` soundness failures, `0` crashes |

The build log of the gauges theory contains one compiler warning (`gauges_build_warning_count: 1`).

---

## Frama-C `34.0~beta` Findings

Per Section 1 of [`../AGENTS.md`](../AGENTS.md), no upstream bug report is created in this repository. The two live defects below are listed for later packaging in the `frama-c` repository.

### Confirmed live defects (2)

Both are reproduced by `run_diff.sh` on live Frama-C (`reproduced_live: true`), disappear when the extracted verified operations run as the domain, and reappear with the upstream variants.

1. **`bug_gauges_pointer_narrow_cast`** (category `soundness`; `gauges_domain.ml:1031-1051` with `992-993` and `1241-1253`). `fits_in_type` keeps the gauge of a pointer for every destination type of a cast, so a pointer cast to a narrower integer keeps the pointer's gauge. Reproducer `repro_ptr_narrow.c`: with `p = a + 3`, `e = (unsigned char)(uintptr_t)p`, `u = e`, the test `u == (uintptr_t)p` is false in the compiled program (sanitizer build clean), yet `frama-c -eva -eva-domains gauges` reports `0` alarms and marks the `else` branch dead; without the domain both branches are reachable. Witnesses (rocq_report id `bug_pointer_narrow_cast`): `refute_pointer_narrow_cast`, `refute_pointer_narrow_cast_assign`, `fixed_pointer_narrow_cast_satisfies_spec`.
2. **`bug_gauges_absolute_pointer_wrap`** (category `soundness_outside_iso_c`; `gauges_domain.ml:1035-1039` with `1011-1014`). With `-warn-unsigned-overflow`, `fits_in_type` skips its range check for pointer types too, although no alarm protects pointer arithmetic. Reproducer `repro_ptr_wrap.c`: `char *p = (char *)16;` decremented `300` times, then `(uintptr_t)p > 100`. The compiled program reaches `wrapped` and `end`; `frama-c -eva -eva-domains gauges -warn-unsigned-overflow` reports `0` alarms and shows no program point after the loop; without the domain all points are reachable. **Caveat, stated explicitly:** the reproducer is not defined ISO C. Arithmetic on a pointer built from an absolute address is undefined behaviour, and the sanitizer build reports it ("applying non-zero offset to non-null pointer"). The result is unsound only with respect to Eva's own semantics, in which arithmetic on absolute addresses wraps. Witnesses (rocq_report id `bug_absolute_pointer_wrap`): `refute_absolute_pointer_wrap`, `fixed_absolute_pointer_wrap_satisfies_spec`.

### Design-level findings on the model (5, not live defects)

These are proved on the model only and were not shown reachable from a C program.

- **`design_join_iterations_swap`** (lines `632-634`): the branch `| 1 ->` of `join_iterations` binds the two coefficient maps in swapped order; on a two-loop instance the transcribed join and widening lose a concrete state of their second argument. The probe did not reproduce it live (`cand_join_iterations_swap`). The verified `g_join` and `g_widen` restore the order.
- **`design_messy_join`** (lines `599-616`, `661-670`, `674`, `694`, `1272`): on loop stacks that differ, upstream's `join` returns its empty state, which describes no concrete state inside a loop. The model returns `None`.
- **`design_gauge_from_state_truncation`** (lines `964-977`): `gauge_from_state` stops at the first loop without a binding and drops the coefficients of the outer loops. Whether upstream can build a state on which this matters is not known; the companions show agreement on dense states.
- **`design_bounds_delta_not_pointwise`** (lines `82-91`): `Bounds.delta` is not the pointwise difference; only an existential reading holds. Not a repair: the operation is unchanged and the specification is the weaker one.
- **`design_mul_ct_zero_imprecise`** (lines `115-120`): `Bounds.mul_ct 0` keeps an infinite end. A loss of precision only. Not a repair: `Gauges_core` keeps the upstream function; the exact one exists in `NegativeWitnesses.v` only.

### Documented preconditions (3, not live defects)

- **`precond_backward_loop_distinct_ids`** (lines `913-921`): `backward_loop` is sound when the loop identifiers of the stack are pairwise distinct.
- **`precond_store_gauge_precise_coeff`** (lines `1057-1075`): `store_gauge` asserts a zero coefficient facing a `PreciseIteration` loop; the model returns `None` and `g_assign` stays total.
- **`precond_empty_loop_stack`** (lines `547-549`, `739-743`): `inc` and `leave_loop` are `assert false` on a state without loop; the model returns `None`.

### Rejected candidates (8)

Recorded in `rejected_candidates` of the diff report: `cand_messy_join_live`, `cand_unsigned_negation_unchecked`, `cand_backward_loop_rounding`, `cand_kill_without_error_top`, `cand_backward_loop_other_base`, `cand_narrowing_wraparound`, `cand_calls`, `cand_join_iterations_swap`.

Two points on evidence:

- **`MessyJoin`.** By direct calls of the installed module (Part D), a join of states of different loop depths returns the empty state, and on that state `incr_loop_counter` and `leave_loop` fail their assertions (lines `549`, `741`), `is_included` raises `Invalid_argument`, and `widen` lets `MessyJoin` escape. These exceptions were observed through direct calls only. Joins of states with different loop stacks do occur in live analyses: when the extracted code runs as an Eva domain, `g_join` returned `None` on `172` to `503` joins per configuration. For upstream's own domain the corresponding empty-state join is inferred from the source, not observed.
- **Manual evidence.** The rejections of `cand_unsigned_negation_unchecked`, `cand_kill_without_error_top`, `cand_backward_loop_other_base` and part of `cand_join_iterations_swap` rest on manual container runs that `run_diff.sh` does not replay.

---

## Differential Probe and Precision Comparison

`run_diff.sh` (seed `42`, `150` random cases) runs five parts inside the Frama-C image:

- **Part A**: four-way build of the oracle and byte comparison.
- **Part B**: the oracle programs under live Eva with the gauges domain, 4 option sets, against a control run without the domain.
- **Part C**: `150` generated snippets (affine, nested, pointer, call, wrapping, `goto` and `switch` families), none dropped for undefined behaviour, under 14 option sets with and without the domain.
- **Part D**: direct calls of `Eva__Gauges_domain.D` (abstract state only) and `150` loop-stack law cases (`0` law failures; `127` operands not included in their join, an incompleteness of `is_included`, not a soundness issue).
- **Part E**: the extracted `Gauges_core` registered as two Eva domains, `gauges-core` (verified operations) and `gauges-core-upstream` (upstream variants).

**Part E glue is trusted testing code.** The registration in [`./diff/diff_probe.ml`](./diff/diff_probe.ml) is hand-written and unverified. It converts Eva values and expressions to the model, canonicalises states (first binding per key, keys sorted), and replaces a `None` from `join`, `widen`, `inc` or `leave_loop` by an absorbing top state. The counters are in the report: per configuration `172` to `503` joins fell back to top; no widening, `inc`, `leave_loop` or conversion fell back; and the verified join and the upstream-variant join never differed on a join that occurred.

Precision is compared on the intervals Eva prints at the show points of the default configuration:

| Comparison | Tighter | Equal | Other side tighter | Incomparable |
| :--- | ---: | ---: | ---: | ---: |
| Upstream gauges vs no domain, oracle programs | `136` | `497` | `0` | `1` |
| Upstream gauges vs no domain, snippets | `619` | `1,450` | `3` | `0` |
| `gauges-core` vs no domain, oracle programs | `134` | `500` | `0` | - |
| `gauges-core` vs no domain, snippets | `532` | `1,540` | `0` | - |
| `gauges-core` vs upstream gauges, oracle programs | `1` | `630` | `3` | - |
| `gauges-core` vs upstream gauges, snippets | `4` | `1,969` | `99` | - |

The snippet rows cover the `2,072` show points Eva printed in the default run, which is not the same count as the `2,039` program points that have concrete records. The extracted domain is never less precise than the analysis without the domain, and is less precise than upstream's gauges domain on `3` and `99` points.

---

## Reproducible Commands (Windows PowerShell)

Run from the repository root. No `-v` bind mount is used ([`../AGENTS.md`](../AGENTS.md), Section 2).

```powershell
# 1. Build the proof image (one time)
docker build -f gauges-verified/docker/Dockerfile.rocq -t gauges-rocq:local gauges-verified

# 2. Replay the proofs offline: stage the domain next to its five sibling theories
$stage = Join-Path $env:TEMP "gauges-stage"
Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
New-Item -ItemType Directory -Force $stage | Out-Null
Copy-Item -Recurse gauges-verified (Join-Path $stage "gauges-verified")
foreach ($d in "hptmap-verified", "ival-verified", "fval-verified", "offsetmap-verified", "cvalue-verified") {
  New-Item -ItemType Directory -Force (Join-Path $stage $d) | Out-Null
  Copy-Item -Recurse (Join-Path $d "rocq") (Join-Path $stage "$d/rocq")
}
$cid = docker create --network=none --entrypoint bash gauges-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/gauges-verified/rocq && bash verify.sh"
try {
  docker cp "$stage/." "${cid}:/tmp/src"
  docker start -a $cid
  docker cp "${cid}:/tmp/work/gauges-verified/rocq/rocq_report.json" gauges-verified/rocq/rocq_report.json
} finally {
  docker rm -f $cid | Out-Null
}

# 3. Host tests and linters
$env:PYTHONIOENCODING="utf-8"
python -m pytest gauges-verified/tests -n auto
python -m ruff check gauges-verified/tests
python -m ruff format --check gauges-verified/tests
python -m mypy gauges-verified/tests

# 4. Offline proof replay and live differential probe through the test suite
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest gauges-verified/tests -n 2
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

The live probe needs the external image `framac-analysis:latest` (or `$env:FRAMAC_IMAGE`). The staging in step 2 must not contain `_build` directories.

---

## Limitations

- The model is standalone: it is not wired into Frama-C, and its link with the upstream OCaml code is a transcription checked by differential testing.
- Bases with variable validity, call handling modes other than the default one, and memexec are outside the model; tracked variables are non-global scalars whose address is not taken.
- Soundness of the pointer cases rests on assumptions A1 to A3 above.
- The bridge limits are those listed under "Not claimed".
- The verified domain is less precise than upstream on `99` snippet show points and `3` oracle show points, and joins of different loop stacks go to top in the glue.
- The second live defect is outside ISO C, and several rejected candidates rest on manual runs that are not replayed.

The trusted computing base is audited in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).
