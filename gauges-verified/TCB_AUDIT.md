# Trusted Computing Base Audit: `Gauges_core`

This audit states what has to be trusted for the claims of [`./README.md`](./README.md) and what was checked mechanically. Figures come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

---

## 1. Rocq Proof and Axiom Boundary

### 1.1 Toolchain

Rocq `9.2.0` (the report records "The Rocq Prover, version 9.2"), Flocq `4.2.2`, upstream `coq-compcert.3.18`, OCaml `5.5.2`, Zarith `1.14`, all pinned in [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq). The layers of that file before `LABEL` are byte-identical to those of the `Engine_core` image (checked by the test suite). The build runs offline (`docker create --network=none`).

### 1.2 Gates of `verify.sh`

[`./rocq/verify.sh`](./rocq/verify.sh) passes 6/6 gates:

1. `source_hygiene`: no `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context` or `Abort` in the comment-stripped `.v` files; ASCII, LF, no tab; no solver cache; shim parity.
2. `clean_build`: `dune build` of the five sibling theories (`HptmapVerified`, `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`) and of `GaugesVerified` from scratch (about `72` seconds on the development machine; the gauges theory emits two warnings, `extraction-default-directory`, one for `Extract.v` and one for `ExtractDiff.v`).
3. `assumption_audit`: every theorem is under `Print Assumptions` in `Extract.v` and falls in one of the three allowed classes.
4. `extraction_hygiene`: no `Obj.magic`, `assert false`, physical equality, mutable reference or float primitive in the two extracted modules; both are identical to the committed files; `Extract.v` and `ExtractDiff.v` state the same directives, every root of `Extract.v` is a root of `ExtractDiff.v`, and every block of `gauges_core_rocq` appears verbatim in `gauges_diff_rocq`.
5. `ocaml_compile_and_smoke`: both modules compile against the shim, the 35 values of `gauges_core_rocq` are checked against a typed signature, the 130 `api_*` values of `gauges_diff_rocq` against `GaugesApi.v`, and a smoke test runs on `gauges_diff_rocq`.
6. `negative_witnesses_and_report`: the `WITNESS` catalogue of `NegativeWitnesses.v` is checked against the theorem names and against the diff report (an entry of class `bug` must be a `known_bugs` entry reproduced live), and the report is written.

### 1.3 Files

| File | Lines | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [`./rocq/GaugesTypes.v`](./rocq/GaugesTypes.v) | 924 | 0 | 24 | Types, `HptmapVerified` `ptree` maps & `gauges_hc_hooks`, concretization |
| [`./rocq/GaugesBounds.v`](./rocq/GaugesBounds.v) | 2,636 | 122 | 103 | Bounds, values, gauges, accessors, `ptree`/`pset` map ops (`*_hc`) |
| [`./rocq/GaugesLattice.v`](./rocq/GaugesLattice.v) | 1,899 | 48 | 58 | Lattice and loop lifecycle (`*_hc`) |
| [`./rocq/GaugesTransfer.v`](./rocq/GaugesTransfer.v) | 2,183 | 40 | 67 | Translation, assignment, backward, calls (`*_hc`) |
| [`./rocq/GaugesCexp.v`](./rocq/GaugesCexp.v) | 698 | 25 | 11 | Checked loop-stack guards, `Base.Variable` rejection, `gauge_cexp` lowering (`*_hc`) |
| [`./rocq/GaugesApi.v`](./rocq/GaugesApi.v) | 784 | 34 | 0 | Exported API (`130` ops including `*_hc` and `pset`) |
| [`./rocq/GaugesCompCertBridge.v`](./rocq/GaugesCompCertBridge.v) | 2,259 | 73 | 42 | CompCert bridge |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 838 | 42 | 5 | Negative witnesses |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 612 | 0 | 0 | Assumption audit and extraction of `gauges_core_rocq` (the 35 values Frama-C names) |
| [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) | 295 | 0 | 0 | Extraction of `gauges_diff_rocq` (131 roots: the 130 operations of the differential harness and `GaugesTypes.base_null`), same directives |

Total: `13,128` lines, `384` Theorems, `310` Lemmas, `694` proved statements, `0` `Admitted`.

### 1.4 Axiom partition

All `384` theorems are audited; `unexpected_axioms` is empty.

| Class | Count | Where |
| :--- | ---: | :--- |
| Closed under the global context | `357` | Every theorem of `GaugesBounds.v`, `GaugesLattice.v`, `GaugesTransfer.v`, `GaugesCexp.v`, `GaugesApi.v`, `NegativeWitnesses.v`, and `46` bridge theorems |
| The 4 standard `Stdlib.Reals` axioms only | `10` | Bridge theorems over Clight expression evaluation (`bridge_sem_binop_sound`, `bridge_sem_neg_sound`, `bridge_sem_cast_sound`, `bridge_sem_lt_sound`, `bridge_no_alarm_wrap`, `bridge_eval_expr_gexp_sem`, `bridge_translate_exp_sound`, `bridge_translate_exp_wrap_sound`, `bridge_expr_defined_sound`, `bridge_guard_lt_sound`) |
| Those 4 axioms plus CompCert's two `Events` parameters | `17` | Bridge theorems about statements and loops (`bridge_sset_*`, `bridge_stmt_*`, `bridge_sloop_*`, `bridge_counted_body_sound`, `bridge_example_a_sound`, `bridge_example_b_sound`) |

The 4 axioms are `ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic` and `FunctionalExtensionality.functional_extensionality_dep`. `Clight.eval_expr` itself depends on them (measured with `Print Assumptions`; see Section 1.2 of [`../docs/PLAN_GAUGES_VERIFIED.md`](../docs/PLAN_GAUGES_VERIFIED.md)); the domain is integer-only and declares no real-valued definition of its own. The two parameters are `Events.external_functions_sem` and `Events.inline_assembly_sem`, declared by CompCert itself; the bridge uses no property of them. No axiom is declared in this directory.

### 1.5 CompCert bridge

`73` theorems and `42` lemmas over `compcert.lib.Integers`, `compcert.common.Values` and `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`, imported directly (no manual mirror; checked by the test suite). What has to be trusted here is the modelling choice, stated in the header of [`./rocq/GaugesCompCertBridge.v`](./rocq/GaugesCompCertBridge.v): tracked variables are Clight temporaries, a base is `Z.pos id`, signedness is given per temporary, `Vundef` and floats are unconstrained, `Archi.ptr64 = true`, and overflow is handled either by the premise `bridge_no_alarm` or by the wrapping configuration. Pointer arithmetic, memory-resident variables, calls, `switch`, `goto` and floats are outside the bridge; the theorems are big-step (terminating executions) and say nothing for `Out_return`; the two example theorems conclude under the hypothesis that the temporary holds an integer at exit.

### 1.6 Negative witnesses

10 entries and `42` closed theorems. The class of an entry is one field of a `WITNESS` line, read by `verify.sh`:

| Class | Entries |
| :--- | :--- |
| `bug` (live, confirmed by the probe) | `bug_gauges_pointer_narrow_cast` (category `soundness`), `bug_gauges_absolute_pointer_wrap` (category `soundness_outside_iso_c`: its reproducer is undefined behaviour in ISO C) |
| `design` (model level only) | `design_join_iterations_swap`, `design_messy_join`, `design_gauge_from_state_truncation`, `design_bounds_delta_not_pointwise`, `design_mul_ct_zero_imprecise` |
| `precond` (model level only) | `precond_backward_loop_distinct_ids`, `precond_store_gauge_precise_coeff`, `precond_empty_loop_stack` |

A refutation is a statement about the transcription of the upstream code in the model (`g_join_upstream`, `g_widen_upstream`, `g_translate_exp_upstream`, `g_assign_upstream`, `g_gauge_from_state_upstream`, or a small function written from the cited lines). That the transcription is faithful is trusted, supported for the two `bug` entries by the live reproduction and by Part E, where the upstream variants reproduce both defects. Two `design` entries are not repairs (`design_bounds_delta_not_pointwise`, `design_mul_ct_zero_imprecise`); see the header of [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v).

---

## 2. OCaml Extraction and Shim Audit

### 2.1 Extraction

[`./rocq/Extract.v`](./rocq/Extract.v) extracts the 35 values that a Frama-C file names (34 `GaugesApi.api_*` operations and `GaugesTypes.base_null`, extracted as `base_null0`) to [`./rocq/extracted/gauges_core_rocq.ml`](./rocq/extracted/gauges_core_rocq.ml) (`2,784` lines) and its `.mli` (`799` lines): this is the module Frama-C links. [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) states the same directives and extracts 131 roots, the 130 `GaugesApi.api_*` values and `GaugesTypes.base_null` (so every root of `Extract.v`), to [`./rocq/extracted/gauges_diff_rocq.ml`](./rocq/extracted/gauges_diff_rocq.ml) (`3,499` lines) and its `.mli` (`1,088` lines), which the differential harness links. Gate 4 and the test suite check the hygiene properties of both modules and that a fresh extraction is identical to the committed one; gate 4 also checks that both files state the same directives, that every root of `Extract.v` is a root of `ExtractDiff.v`, and that every block of `gauges_core_rocq.{ml,mli}` appears verbatim in `gauges_diff_rocq.{ml,mli}`, so the code Frama-C links is code the harness runs.

### 2.2 Shim

[`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` lines) is byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) (checked by `verify.sh` and by the test suite). The extracted code (`gauges_diff_rocq`; `gauges_core_rocq` references a subset) references 32 names of it: the type `z` and the 31 values `z_zero`, `z_one`, `z_2p`, `z_case`, `z_n_case`, `z_pos_case`, `z_succ`, `z_pred_double`, `z_double`, `z_add`, `z_sub`, `z_mul`, `z_opp`, `z_abs`, `z_min`, `z_max`, `z_eqb`, `z_leb`, `z_ltb`, `z_geb`, `z_gtb`, `z_fdiv`, `z_fmod`, `z_ediv`, `z_gcd`, `z_pow`, `z_land`, `z_lxor`, `z_log2`, `z_shiftl`, `z_shiftr`. There is no float shim and no C stub. The only direct standard-library reference of the extracted code is `Stdlib.succ`.

### 2.3 Extraction realizations

- `Z`, `N`, and `positive` are realized by Zarith integers through the shim; `nat` is realized by OCaml `int` (`0`, `Stdlib.succ`). The `nat`-to-`int` realization is exact only below `max_int`; no proof bounds the `nat` values of the model, which is a trusted point of the extraction.
- `Extract.v` also carries inexact pruning stubs for standard-library functions that the extracted operations do not reach (for example `Pos.sub_mask`, `Pos.sqrtrem`, `Pos.iter`). They exist to keep unused code out of the extraction. The test suite checks that none of the stub bodies occurs in the extracted `.ml`, with one exception: the body of the `Pos.size_nat` stub, `(fun _ -> 0)`, is textually the same as the two exact arms of the extracted `Z.to_nat`, so the suite checks instead that these two arms are its only occurrences. A stub that became reachable would have to be replaced by an exact realization.

### 2.4 Trusted

The Rocq kernel and extractor, Flocq and CompCert definitions, `ocamlopt`, Zarith and GMP, and the shim.

### 2.5 Not in the proof TCB

The Python test suite, `verify.sh` as a script, the differential probe and the C99 oracle are checking tools: an error in them can hide a problem but cannot make a Rocq theorem false.

---

## 3. C99 Oracle and Differential Probe Audit

### 3.1 Oracle

[`./diff/c99_gauges_oracle.c`](./diff/c99_gauges_oracle.c) holds `143` programs and produces `20,433` records. `run_diff.sh` builds it with `gcc` and `clang` at `-O2` and `-O0` under `-std=c99 -Wall -Wextra -Werror` and compares the four outputs byte for byte. The oracle is hand-written and unverified; its contract (program markers, snapshot statements, the `OBSERVE_BASE` extension for pointer offsets, deterministic input enumeration, self-checks) is in its header and checked syntactically by the test suite. Freedom from undefined behaviour of the oracle programs is by construction and by four-way agreement, not proved.

### 3.2 Probe

[`./diff/diff_probe.ml`](./diff/diff_probe.ml) (unverified OCaml) drives Frama-C `34.0~beta`:

- Parts B and C check that every concrete record lies in what Eva prints with the gauges domain, and run a control without the domain. Records after a true alarm are excluded and counted. The generated snippets are built with `-std=gnu99` and also run under `clang -fsanitize=undefined,address`; none was dropped.
- Part D calls the installed module directly; only the abstract state type of `Eva__Gauges_domain.D` is reachable.
- Part E registers the extracted code as the Eva domains `gauges-core` and `gauges-core-upstream` and runs `77,581` checks for each, with `0` soundness failures and `0` crashes.

**The Part E glue is trusted testing code.** It converts Eva values, expressions and locations to the model, canonicalises states (first binding per key kept, keys sorted), and turns a `None` from `join`, `widen`, `inc` or `leave_loop` into an absorbing top state. A wrong conversion could hide or create a failure. The fallbacks are counted in the report: only joins fell back (per configuration, between 172 and 503 of 10,745 to 39,535 joins), and no conversion fell back. Part E is therefore evidence about the extracted operations as driven by this glue on these programs, not a proof about an integration into Eva.

### 3.3 What the probe does not establish

- The run is seeded (`42`, `150` random cases) and finite.
- Some rejected candidates rest on manual container runs that are not replayed (listed in [`./README.md`](./README.md)).
- The exceptions of the `MessyJoin` path were observed by direct calls only; for upstream's own domain, the empty-state join during an analysis is inferred from the source.
- Per [`../AGENTS.md`](../AGENTS.md), no upstream report is created in this repository.
