# `Eacsl_core`: Formally Verified Model of the Frama-C E-ACSL Runtime Assertion Checker

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A translation from a term and predicate language over integers (arithmetic, shifts, bitwise operators, conditionals, let, dereference, bounded quantifiers and memory predicates) to an expression language with guards and quantifier loops, with evaluators for both. The program state has integer variables, pointer variables, a load function and an observation memory made of a list of blocks.
>
> **Central types:** `term` (inductive type, `8` constructors, [`EacslTypes.v`](./rocq/EacslTypes.v)); `pred` (inductive type, `13` constructors, [`EacslTypes.v`](./rocq/EacslTypes.v)); `cexp` (inductive type, `20` constructors, [`EacslTranslate.v`](./rocq/EacslTranslate.v)); `state` (record, `4` fields, [`EacslTypes.v`](./rocq/EacslTypes.v)).
>
> **Limits of the model:**
>
> - Terms are integer-valued; real and floating-point terms, logic functions and labels are not constructors of the term type. (`term` in [`EacslTypes.v`](./rocq/EacslTypes.v))
> - Dereference and the memory predicates take a pointer variable index and an element size, not an arbitrary pointer-valued term. (`term` in [`EacslTypes.v`](./rocq/EacslTypes.v))
> - The translation target is an expression type; statements, declarations and functions of the instrumented program are not modelled. (`cexp` in [`EacslTranslate.v`](./rocq/EacslTranslate.v))
> - The observation memory is a list of blocks, each with a base, a size, liveness, read-only and heap flags and a per-byte initialisation function. (`block` in [`EacslTypes.v`](./rocq/EacslTypes.v))
>
> **Operations:** `58` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `16` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `29` class A1, `2` class B, `27` class C (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `1` of the operations that analyses call received the same arguments in every counted call. Analyses also call `1` function of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-19`. The differential script passed on `2026-12-19` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Stage 33 of the verification campaign. `Eacsl_core` formalizes the core of the Frama-C E-ACSL plugin (runtime assertion checking of ACSL annotations) in Rocq 9.2 against upstream CompCert 3.18 and Flocq 4.2.2, extracts it to OCaml 5.5.2, and checks it differentially against the live plugin and its compiled runtime.

Upstream under test: Frama-C `35.0~~dev (Bromine)`, source tree `VERSION 35~dev`, git `438c6df2c` (2026-12-04), from the local image `framac-dropin-src:local`. The image `framac-analysis:latest` named in the stage brief is not present on this host, and the plugin it ships is not `34.0~beta`; every defect below was observed on `35.0~~dev` only (see [`../docs/PLAN_EACSL_VERIFIED.md`](../docs/PLAN_EACSL_VERIFIED.md)).

Modeled subsystems (upstream paths under `plugins/e-acsl/src/` and `share/e-acsl/`):

1. Number typing: `analyses/interval.ml`, `analyses/typing.ml` (interval inference, C integer versus GMP selection, quantifier counters, range sizes, `(real)` casts).
2. RAC translation: `code_generator/translate_terms.ml`, `translate_predicates.ml`, `loops.ml`, `quantif.ml`, `assert.ml`, `analyses/bound_variables.ml` (guards, short-circuiting, bounded quantifiers, value registration).
3. Memory observation: `code_generator/memory_translate.ml` and the segment runtime `observation_model/segment_model/` (`\valid`, `\valid_read`, `\initialized`, `\base_addr`, `\offset`, `\block_length`, `\freeable`, `\separated`, temporal timestamps, relevance slicing, shadow accesses).
4. Floats: IEEE-754 `binary32` / `binary64` versus exact rationals, literal emission (`Cil.kfloat` + `Floating_point.pretty`).

## Verification Summary

| Item | Result |
| --- | --- |
| Rocq gates ([`./rocq/verify.sh`](./rocq/verify.sh)) | 6/6 passed, offline, [`./rocq/rocq_report.json`](./rocq/rocq_report.json) |
| Proved statements | 256 (168 Theorems + 88 Lemmas), 0 `Admitted` |
| Assumption audit (every Theorem) | 137 closed, 25 Stdlib.Reals only, 6 Stdlib.Reals + CompCert `Events` parameters (all in the bridge), 0 unexpected axioms |
| Rocq sources | 9 files, 5,258 lines (largest: [`./rocq/EacslTranslate.v`](./rocq/EacslTranslate.v), 1,195) |
| Extracted OCaml | [`./rocq/extracted/eacsl_core_rocq.ml`](./rocq/extracted/eacsl_core_rocq.ml) (4,062 lines) and `.mli` (1,030 lines); 68 `api_*` operations (54 verified + 14 `_upstream`) |
| Differential campaign ([`./diff/run_diff.sh`](./diff/run_diff.sh)) | 5/5 parts passed, offline, [`./diff/diff_report.json`](./diff/diff_report.json) |
| Live defects | 10 confirmed, issues #182 to #191 |

Differential parts:

- Part A: C99 oracle [`./diff/c99_eacsl_oracle.c`](./diff/c99_eacsl_oracle.c), 1,125 lines (19 facts, 1,034 arithmetic, 30 binary64, 12 binary32, 30 `%.12g` records), byte-identical under gcc and clang at `-O0` and `-O2`, clean under gcc ASan+UBSan (clang's sanitizer runtimes are not installed in the image).
- Part B: 18 live defect reproducers and 10 controls in [`./diff/live/`](./diff/live/), each built with `e-acsl-gcc` and run; 18/18 reproduce the defect, 10/10 controls match the ACSL ground truth.
- Part C: 40 seeded programs with 1,000 non-blocking `check` annotations (520 true, 480 false); 1,000/1,000 live outcomes agree with the exact Python truth and with the extracted `api_eval_pred` (three-way). This part found defect #191.
- Part D: a module loaded into live Frama-C compares the kernel's `Floating_point.pretty` with `api_print_g12` (2,009/2,009 agree; 1,939 of the printed constants do not read back to the same double) and `Ival.c_rem` with `api_rem_type_upstream` (1,502/1,502 agree, 109 cases where upstream types `MIN % -1` in `int`); 13/13 structural signatures of the defects in the generated C and runtime sources.
- Part E: [`./diff/diff_probe_extracted.ml`](./diff/diff_probe_extracted.ml) runs 38,124 checks over all 68 operations (oracle records, every `_upstream` model on its live reproducer and control, randomized interval / typing / typed RAC / memory / float sweeps, the 1,000 Part C cases); 4/4 intentional mutants caught.

## File Index

| File | Content |
| --- | --- |
| [`./rocq/EacslTypes.v`](./rocq/EacslTypes.v) | ACSL fragment (terms, predicates, memory predicates), number kinds, observation memory, 3-valued semantics |
| [`./rocq/EacslTyping.v`](./rocq/EacslTyping.v) | Interval inference (`interval_of_term_sound`), type selection (`type_of_term_no_overflow`, C99 6.5.5p6 division overflow), operand typing of quantifier guards / range sizes / `(real)` / `%` |
| [`./rocq/EacslMemory.v`](./rocq/EacslMemory.v) | Runtime queries versus ACSL semantics, block operations, base / offset / length, freeable, separated, relevance slicing, temporal timestamps, shadow accesses |
| [`./rocq/EacslTranslate.v`](./rocq/EacslTranslate.v) | Typed machine-width vs. GMP instrumented IR (`tr_typed_correct`, `tr_term_typed_no_overflow`, `rac_typed_sound`, `rac_sound`, `rac_complete`, `rac_no_false_alarm`, `rac_no_ub`, `rac_regs_no_ub`), AST `\exists` guard extraction (`extract_exists_ast`, `tr_exists_ast_sound`), upstream translation models |
| [`./rocq/EacslFloat.v`](./rocq/EacslFloat.v) | `bf_to_Q_exact`, real comparisons, signed zero, NaN, truncation, `%.12g` literal model |
| [`./rocq/EacslApi.v`](./rocq/EacslApi.v) | 68 flat extractable operations |
| [`./rocq/EacslCompCertBridge.v`](./rocq/EacslCompCertBridge.v) | Bridges to CompCert `Integers` (32-bit and 64-bit), `Floats`, `Memory` (`mem_refines` across `alloc`/`free`/`store`/`load`), `Cop` (`machine_eval` / `type_of_term`), `Clight`, `ClightBigstep` (empty and non-empty quantifier loops) |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | `WITNESS` catalogue, `refute_buggy_*` / `fixed_*_satisfies_spec` pairs and companions |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for all 168 Theorems, extraction |
| [`./diff/diff_driver.py`](./diff/diff_driver.py), [`./diff/seeded_snippets.py`](./diff/seeded_snippets.py), [`./diff/diff_probe_upstream.ml`](./diff/diff_probe_upstream.ml) | Differential driver, Part C generator, Part D probe |
| [`./tests/test_eacsl_verified.py`](./tests/test_eacsl_verified.py) | Host QA suite |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base and modeling caveats |

## Confirmed Live Defects (Frama-C `35.0~~dev`)

Every defect has a live reproducer and control (Part B), a structural signature (Part D), a model-agreement check (Part E), and a `refute_buggy_<stem>` / `fixed_<stem>_satisfies_spec` pair in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v). Labels: `bug`, `upstream-pending`, plus `soundness` where marked.

| Issue | Defect ID | Class | Upstream location | Live symptom |
| --- | --- | --- | --- | --- |
| [#182](https://github.com/Harvester57/Frama-C-verification/issues/182) | `bug_float_literal_trunc` | Soundness | `translate_terms.ml:125-128`, `floating_point.ml:123-130` | `f != 0.1f` passes for `f == 0.1f`: the literal is printed as `0.10000000149` |
| [#183](https://github.com/Harvester57/Frama-C-verification/issues/183) | `bug_initialized_empty_range` | Soundness | `e_acsl_segment_observation_model.c:222-235` | `!\initialized(&x + (1 .. 0))` passes: the runtime has no `size == 0` case |
| [#184](https://github.com/Harvester57/Frama-C-verification/issues/184) | `bug_tif_register_unguarded` | UB introduced by E-ACSL | `translate_terms.ml:829-850` | `(p != \null ? *p : 0) == 0` segfaults; a `\let` in a branch makes the output uncompilable |
| [#185](https://github.com/Harvester57/Frama-C-verification/issues/185) | `bug_range_size_stale_n2` | UB introduced by E-ACSL | `memory_translate.ml:206-227` | C integers passed as `mpz_t` in `\valid(p + (n1 .. n2))`: segfault |
| [#186](https://github.com/Harvester57/Frama-C-verification/issues/186) | `bug_quantif_guard_stale_bound` | UB and crash | `loops.ml:326-346` | `\forall long long i` near `LLONG_MAX`: segfault, or fatal `Cil.mkBinOp` |
| [#187](https://github.com/Harvester57/Frama-C-verification/issues/187) | `bug_real_cast_arith_crash` | Crash | `translate_terms.ml:541-559` | `(real)a / b` hits `Assertion failed` at line 557 |
| [#188](https://github.com/Harvester57/Frama-C-verification/issues/188) | `bug_ull_bitfield_gmp_crash` | Crash | `gmp.ml:100-112` | `unsigned long long` bit-field: "Taking the address of a bitfield" |
| [#189](https://github.com/Harvester57/Frama-C-verification/issues/189) | `bug_rem_int_min_overflow` | UB introduced by E-ACSL | `interval.ml:340` | `x % y == 0` with `INT_MIN`, `-1` computed in `int`: SIGFPE |
| [#190](https://github.com/Harvester57/Frama-C-verification/issues/190) | `bug_runtime_shadow_misaligned` | UB in the runtime | `e_acsl_segment_tracking.c:288-291,485,507` | misaligned `uint64_t` shadow accesses (UBSan) |
| [#191](https://github.com/Harvester57/Frama-C-verification/issues/191) | `bug_exists_conjunct_dropped` | Soundness | `bound_variables.ml:578-604` | `\exists i; 0 <= i <= 1 && i == 100 && i >= 0` passes: `i == 100` is dropped |

Warned limitations (not counted as defects, every one is reported by E-ACSL with a warning and the annotation is ignored): `long long` requiring GMP, `\abs`, `\min`, `\max`, `\sum`, `\product`, `\numof`, `\dangling`, `\is_finite` and the other float predicates, `\round_float`, `\sqrt`, `\floor`, `\ceil`, bitwise operators on GMP values, function pointers ("may introduce too limited instrumentation").

## Reproducing Offline

```powershell
.\tools\rocq_dev.ps1 init eacsl -Image eacsl-rocq:local
```

The 6-gate verification runs `cd eacsl-verified/rocq && ./verify.sh` inside `eacsl-rocq:local` (built from [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)) with `fval-verified/rocq` staged next to it for shim parity; the differential campaign runs `cd eacsl-verified/diff && ./run_diff.sh` inside `framac-dropin-src:local`. Both use `docker create --network=none`, `docker cp`, `docker start -a`, `docker cp`, `docker rm -f` (no bind mounts), as automated by the Docker-gated test:

```powershell
$env:FRAMAC_DOCKER_TESTS = "1"; pytest eacsl-verified/tests -n 0
```
