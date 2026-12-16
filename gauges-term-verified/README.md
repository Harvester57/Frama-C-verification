# `GaugesTerm_core`: Formally Verified Loop-Counter Termination Analysis over `Gauges_core`

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A termination verdict lattice over loop iteration bounds imported from the gauges stage, a Bourdoncle weak topological ordering tree over integer loop identifiers, an integer-keyed call graph with iterative leaf-peeling acyclicity ranks, a mixed-radix lexicographic counter measure, and an ACSL loop-variant expression builder.
>
> **Central types:** `term_verdict` (inductive type, `3` constructors, [`TermTypes.v`](./rocq/TermTypes.v)); `wto_elem` (inductive type, `2` constructors, [`TermTypes.v`](./rocq/TermTypes.v)); `cg_graph` (definition, [`TermTypes.v`](./rocq/TermTypes.v)); `variant_expr` (inductive type, `1` constructor, [`TermWTO.v`](./rocq/TermWTO.v)).
>
> **Limits of the model:**
>
> - Loop iteration bounds are consumed from the gauges stage iter_info and gstate_ext types; this stage does not add new backward guard-reduction transfer functions. (`extract_loop_bound` in [`TermTypes.v`](./rocq/TermTypes.v))
> - Call-graph vertices and WTO loop heads are mathematical integers; resolving indirect calls and detecting non-terminating loop exits are caller-supplied booleans checked before accepting any finite bound. (`classify_loop_verdict` in [`TermTypes.v`](./rocq/TermTypes.v))
> - Well-foundedness of nested WTO loops and interprocedural calls is proved over explicit bounded counter vectors and verified topological ranks, linked to upstream CompCert Clight small-step silent traces under caller-supplied step-measure hypotheses. (`wto_counter_step` in [`TermWTO.v`](./rocq/TermWTO.v))
> - Emitted ACSL loop variants have the single form bound minus counter (VE_SubBoundCounter); concrete C expression synthesis is performed by the OCaml adapter. (`variant_expr` in [`TermWTO.v`](./rocq/TermWTO.v))
>
> **Operations:** `14` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). The verified fork holds no module of this stage: its `14` operations are class C (the stage has a differential report; method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*).
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The differential script passed on `2026-12-16` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

`GaugesTerm_core` is a Rocq `9.2.1` verified termination-certification core built directly on [`../gauges-verified/README.md`](../gauges-verified/README.md) (`Gauges_core`) and upstream `coq-compcert.3.18` (`Smallstep` / `Clight` / `ClightBigstep`), following the unified Track B stack of [`../AGENTS.md`](../AGENTS.md). It proves that finite non-negative upper bounds on every WTO loop counter together with an acyclic reachable call graph refute infinite silent execution in CompCert `Clight` (`Smallstep.forever_silent`, `Smallstep.forever_silent_N`, `Smallstep.forever`, `Smallstep.forever_N`) and certify sound ACSL `loop variant` expressions (`M - k`).

---

## File Index

| File | Role |
| :--- | :--- |
| [`./rocq/TermTypes.v`](./rocq/TermTypes.v) | Termination verdict lattice (`term_verdict`, `unknown_reason`), WTO trees (`wto_elem`, `wto_partition`), sound `Gauges_core` `iter_info`/`gstate_ext` bound extraction, Nonterm-first and overflow-tainted loop classification, and call-graph leaf-peeling acyclicity (`cg_is_acyclic`, `cg_recursive_nodes`) |
| [`./rocq/TermWTO.v`](./rocq/TermWTO.v) | Constructive well-foundedness of nested WTO counter transitions (`wto_bounded_counters_wf`), computable mixed-radix step ranking (`wto_step_rank_Z`, `wto_max_steps_Z`), interprocedural acyclic call-graph composition (`interproc_acyclic_term`), function verdict aggregation (`eval_function_verdict`), and verified ACSL `loop variant` emitter (`emit_loop_variant`) |
| [`./rocq/TermApi.v`](./rocq/TermApi.v) | Non-dependent OCaml-facing API facade (`15` `api_term_*` operations) and closed top-level soundness wrapper theorems |
| [`./rocq/TermCompCertBridge.v`](./rocq/TermCompCertBridge.v) | Direct bridge to upstream CompCert `3.18` (`Smallstep`, `Events`, `Values`, `Integers`, `Clight`, `ClightBigstep`) refuting infinite silent traces (`clight_gauges_bounded_no_forever`) with zero manual CompCert mirrors |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | Six negative/positive witness pairs (`W1`–`W6`) refuting classic termination soundness traps against `GaugesTerm_core` |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` audit (`203` statements: `192` closed, `1` Reals-only, `10` Reals+CompCert, `0` unexpected) and Zarith extraction of `gauges_term_core_rocq` (`14` Frama-C-facing operations) |
| [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) | Identical `114` Zarith directives extracting `gauges_term_diff_rocq` (`28` harness roots, including all `15` `api_term_*` operations and `7` computable `NegativeWitnesses` functions) |
| [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) | Zarith shim, byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) |
| [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json) | Offline verification pipeline and machine-readable proof/extraction report |
| [`./diff/c99_term_oracle.c`](./diff/c99_term_oracle.c) | Four-way ISO C99 runtime iteration-count oracle and bounded probes for `30` adversarial non-terminating controls |
| [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json) | Extracted OCaml differential probe, offline runner, and structured differential report |
| [`./tests/test_gauges_term_verified.py`](./tests/test_gauges_term_verified.py) | Host `pytest` gate suite covering source hygiene, extraction hygiene, `rocq_report.json`, `diff_report.json`, and documentation links |
| [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) | Thin Track B base image shim (`FROM ${TRACK_B_BASE}`) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base audit |

---

## Exported API (`15` `api_term_*` Operations)

[`./rocq/TermApi.v`](./rocq/TermApi.v) exposes `15` non-dependent operations over unbounded Zarith integers:

| Group | Operations |
| :--- | :--- |
| Bound extraction & merge | `api_term_extract_iter_bound`, `api_term_extract_loop_bound`, `api_term_merge_bound` |
| Loop classification & verdict lattice | `api_term_classify_loop`, `api_term_join_verdict`, `api_term_verdict_is_terminates`, `api_term_verdict_bound` |
| WTO structure & step ranking | `api_term_wto_heads`, `api_term_wto_is_well_formed`, `api_term_wto_step_rank`, `api_term_wto_max_steps` |
| Call-graph acyclicity & interprocedural composition | `api_term_cg_is_acyclic`, `api_term_cg_recursive_nodes`, `api_term_eval_function` |
| ACSL variant emission | `api_term_emit_loop_variant` |

---

## Negative Witnesses (`W1`–`W6`)

[`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) proves six pairs of refutation and soundness theorems (all closed under the global context):

1. **`W1` (`wrapping_u32_counter`)**: Truncating loop counters modulo `2^32` yields a spurious upper bound (`4294967295`) on unbounded loops (`while (1)`); `api_term_extract_iter_bound` operates in unbounded `Z` and returns `None` when `gb_hi = None`.
2. **`W2` (`ignore_backgoto`)**: Checking only structured CIL loops misses backward-`goto` cycles (`WtoComp 42 [WtoNode 43]`); `api_term_eval_function` over all `api_term_wto_heads` catches them.
3. **`W3` (`missing_mutual_rec_scc`)**: Checking only direct self-loops accepts mutual recursion (`1 -> 2 -> 1`); `api_term_cg_is_acyclic` and `api_term_cg_recursive_nodes` catch arbitrary cycles and all callers reaching them.
4. **`W4` (`bound_before_nonterm`)**: Inspecting a finite `gb_hi` before checking `Nonterm` exit-unreachability or `overflow_tainted` (observed in Phase 0 on `for (int i = 0; i != 1000; i += 3)` where signed-overflow truncation leaves `gb_hi = Some 715827881`) falsely reports `TV_Terminates`; `api_term_classify_loop` enforces strict guard precedence (`is_rec_or_partial` -> `Nonterm` -> `overflow_tainted` -> `bound`).
5. **`W5` (`inner_resets_outer`)**: Allowing an inner loop step to reset an enclosing outer counter admits alternating infinite traces (`[1; 0] -> [0; 1] -> ...`); `TermWTO.wto_counter_step` enforces outer-counter preservation and strict decrease of `api_term_wto_step_rank`.
6. **`W6` (`nondivisible_neq_step`)**: Using `floor((n - i0) / step)` for `i != n` without checking `(n - i0) mod step = 0` falsely certifies `for (int i = 0; i != 11; i += 2)`; exact divisibility rejects non-divisible loops while certifying divisible ones.

---

## Differential Oracle and Non-Terminating Controls

[`./diff/run_diff.sh`](./diff/run_diff.sh) runs offline (`--network=none`) inside `framac-dropin-src:local`:

- **4-way C99 Runtime Oracle + ASan/UBSan**: [`./diff/c99_term_oracle.c`](./diff/c99_term_oracle.c) compiles with `gcc -O0`, `gcc -O2`, `clang -O0`, `clang -O2` (`-std=c99 -Wall -Wextra -Werror`), and `clang -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`, verifying byte-identical outputs across all 5 builds.
- **Terminating Loops & ACSL Variants**: Checks concrete iteration counts (`0 <= k <= M`) across affine, countdown, non-unit stride, divisible `!=`, symbolic parameter sweeps, safe unsigned counters, pointer traversals, backward `goto`s, early `break`, `continue`, and helper calls, checking non-negativity and strict decrease of `M - j` on every iteration, plus strict `api_term_wto_step_rank` decrease across 2D rectangular, 2D triangular, 3D, and nested backward-`goto` traces.
- **30 Adversarial Non-Terminating Controls**: Executes bounded-step probes (`MAX_STEPS = 10000`) across all `30` non-terminating controls (`nonterm_unsigned_wrap`, `nonterm_step_skip`, `nonterm_backward_goto`, `nonterm_recursion`, `nonterm_data_ptr`) confirming every control hits the step cap without exiting AND `GaugesTerm_core` yields `0 / 30` false `TV_Terminates` verdicts.
- **Live Frama-C Cross-Check**: Runs stock Frama-C (`-eva -eva-domains gauges -nonterm`) on terminating and non-terminating C programs to confirm agreement on exit reachability and non-termination warnings.

---

## Reproducible Commands (Windows PowerShell)

All Docker runs execute offline (`--network=none` + `docker cp`, never `-v` bind mounts) per [`../AGENTS.md`](../AGENTS.md) Section 2.

```powershell
# 1. Host tests and linters
$env:PYTHONIOENCODING="utf-8"
python -m pytest gauges-term-verified/tests
python -m ruff check gauges-term-verified/tests
python -m mypy gauges-term-verified/tests
```

The trusted computing base is documented in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).
