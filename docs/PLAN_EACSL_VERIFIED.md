# Verification Plan: `Eacsl_core` (`eacsl-verified/`)

## 1. Objective

Formally verify the Frama-C E-ACSL runtime assertion checking core against upstream CompCert `3.18` (`Integers`, `Floats`, `Values`, `Memdata`, `Memory`, `Cop`, `Clight`, `ClightBigstep`) on unified Track B (`Rocq 9.2.0`, `Flocq 4.2.2`, `CompCert 3.18`, `OCaml 5.5.2`, `Zarith 1.14`), extract it to OCaml, and run a live differential, C99 oracle and bug-hunting campaign against `frama-c -e-acsl`, `e-acsl-gcc` and the E-ACSL runtime:

1. Interval inference and number typing (`analyses/interval.ml`, `analyses/typing.ml`): C integer versus GMP selection with an exact no-overflow guarantee.
2. RAC translation (`code_generator/translate_terms.ml`, `translate_predicates.ml`, `loops.ml`, `quantif.ml`, `assert.ml`, `analyses/bound_variables.ml`): no false pass, no false alarm, no undefined behavior in the instrumentation.
3. Memory observation (`code_generator/memory_translate.ml`, `share/e-acsl/observation_model/segment_model/`): runtime queries, block operations, temporal timestamps, relevance slicing.
4. Floats: IEEE-754 against exact rationals, literal emission.

## 2. Module Decomposition

All modules under [`../eacsl-verified/rocq/`](../eacsl-verified/rocq/) stay below 1,200 lines:

1. `EacslTypes.v`: deep-embedded ACSL fragment, number kinds, observation memory, 3-valued semantics.
2. `EacslTyping.v`: interval inference and type selection (`interval_of_term_sound`, `type_of_term_no_overflow`), operand typing models.
3. `EacslMemory.v`: runtime queries versus ACSL semantics, block operations, freeable, separated, slicing, temporal, shadow accesses.
4. `EacslTranslate.v`: instrumented IR and verified translation (`rac_sound`, `rac_complete`, `rac_no_false_alarm`, `rac_no_ub`, `rac_regs_no_ub`), upstream translation models.
5. `EacslFloat.v`: Flocq-based exact rationals, real comparisons, literal emission.
6. `EacslApi.v`: 65 flat extractable operations (52 verified + 13 `_upstream`).
7. `EacslCompCertBridge.v`: direct CompCert bridge with `ClightBigstep.exec_stmt` worked examples.
8. `NegativeWitnesses.v`: `WITNESS` catalogue with paired refutations.
9. `Extract.v`: assumption audit of every Theorem and extraction.

## 3. Live Defects Refuted and Reproduced

Hunting covered ten batches of probes (about 380 programs, each built with `e-acsl-gcc` and run, then rebuilt with UBSan), the C99 oracle, and the seeded Part C campaign. Confirmed defects (GitHub issues on `Harvester57/Frama-C-verification`, labels `bug`, `upstream-pending`, and `soundness` where marked):

1. `bug_float_literal_trunc` (#182, soundness): exactly representable float literals are emitted with 12 significant digits (`translate_terms.ml:125-128`, `floating_point.ml:123-130`).
2. `bug_initialized_empty_range` (#183, soundness): runtime `eacsl_initialized` has no `size == 0` case (`e_acsl_segment_observation_model.c:222-235`).
3. `bug_tif_register_unguarded` (#184): values of conditional-term branches are registered outside the guard: NULL dereference, out-of-bounds read, or uncompilable output with a `\let` (`translate_terms.ml:829-850`).
4. `bug_range_size_stale_n2` (#185): stale C typing of the range bounds inside GMP computations (`memory_translate.ml:206-227`).
5. `bug_quantif_guard_stale_bound` (#186): GMP quantifier counter compared with a C-typed bound (`loops.ml:326-346`): segfault or fatal `Cil.mkBinOp`.
6. `bug_real_cast_arith_crash` (#187): arithmetic on `(real)` casts reaches `assert (is_integral ...)` (`translate_terms.ml:541-559`).
7. `bug_ull_bitfield_gmp_crash` (#188): `Gmp.init_set` takes the address of an `unsigned long long` bit-field (`gmp.ml:100-112`).
8. `bug_rem_int_min_overflow` (#189): `%` typed from `Ival.c_rem`, so `INT_MIN % -1` is computed in `int` (`interval.ml:340`).
9. `bug_runtime_shadow_misaligned` (#190): misaligned word accesses to the shadow memory (`e_acsl_segment_tracking.c:288-291,485,507`).
10. `bug_exists_conjunct_dropped` (#191, soundness): `\exists i; lo <= i <= hi && A && B` loses `A` (`bound_variables.ml:578-604`).

Constructs that E-ACSL reports as not supported and ignores (warned) are documented in [`../eacsl-verified/README.md`](../eacsl-verified/README.md) and are not counted as defects.

## 4. Verification Gates

- [`../eacsl-verified/rocq/verify.sh`](../eacsl-verified/rocq/verify.sh): `source_hygiene`, `clean_build`, `assumption_audit`, `extraction_hygiene`, `ocaml_compile_and_smoke`, `negative_witnesses_and_report` (every `bug` witness must be `confirmed_live` in the differential report).
- [`../eacsl-verified/diff/run_diff.sh`](../eacsl-verified/diff/run_diff.sh): Parts A (C99 oracle), B (live reproducers and controls), C (seeded programs, three-way), D (direct OCaml probe of `Floating_point.pretty` and `Ival.c_rem`, structural signatures), E (extracted harness with mutants).
- [`../eacsl-verified/tests/test_eacsl_verified.py`](../eacsl-verified/tests/test_eacsl_verified.py): host checks of both reports, hygiene, shim and Dockerfile parity, witness catalogue, Markdown, and a Docker-gated offline replay.

All gates follow [`../AGENTS.md`](../AGENTS.md): offline containers without bind mounts, zero `Admitted`, zero custom axioms, byte-identical shims, LF line endings, explicit relative links, no emojis.

## 5. Shipped Results and Plan Deviations

- Rocq (`6/6` gates): 9 files, 3,981 lines, 201 proved statements (144 Theorems + 57 Lemmas), 0 `Admitted`; assumption classes 120 closed, 19 Stdlib.Reals only, 5 Stdlib.Reals + CompCert `Events` (bridge only), 0 unexpected. 65 extracted operations (52 verified + 13 `_upstream`). Metrics in [`../eacsl-verified/rocq/rocq_report.json`](../eacsl-verified/rocq/rocq_report.json).
- Differential (`5/5` parts): Part A 1,125 oracle lines (19 facts); Part B 18/18 reproducers, 10/10 controls; Part C 40 programs, 1,000/1,000 checks in three-way agreement; Part D 2,009/2,009 printer comparisons, 1,502/1,502 remainder-typing comparisons, 13/13 structural signatures; Part E 36,623 checks over 65/65 operations, 4/4 mutants caught. Metrics in [`../eacsl-verified/diff/diff_report.json`](../eacsl-verified/diff/diff_report.json).
- Deviation, upstream version: the brief targets Frama-C `34.0~beta` in `framac-analysis:latest`; that image is absent and the only local Frama-C image, `framac-dropin-src:local`, is `35.0~~dev (Bromine)` (git `438c6df2c`, 2026-12-04). All defects were observed on that version only; their presence in `34.0~beta` is not established.
- Deviation, file names: the brief's `mmodel_analysis.ml` and `translate_rtes.ml` are `analyses/memory_tracking.ml` and `analyses/rte_analysis.ml` in this tree; `bound_variables.ml` and `loops.ml` carry the quantifier logic.
- Deviation, Part D: the internal `E_ACSL__Interval` / `E_ACSL__Typing` modules need a full E-ACSL project context, so Part D probes the public kernel functions they call (`Floating_point.pretty`, `Ival.c_rem`) and checks structural signatures in the generated C, as allowed by the brief.
- Deviation, sanitizers: clang's ASan/UBSan runtimes are missing in the image; Part A uses gcc for the sanitizer build. ASan cannot be combined with the E-ACSL runtime (it replaces `malloc`), so the instrumented-binary sweep used UBSan only.
- Deviation, scope of the translation proof: the verified translation covers integer terms; real terms are covered by the float module and the `(real)` typing model, not by `EacslTranslate.v`. The `ClightBigstep` part consists of worked examples, not a general simulation.
- Deviation, brief items not delivered: the embedded syntax has no `\at` / label environments or snapshot bindings, no float or rational terms (floats are handled at the value level in `EacslFloat.v`), and no `\freeable`, `\dangling`, `\is_finite` or `\is_NaN` predicates (`\freeable` and `\dangling` are modeled as runtime queries in `EacslMemory.v`, `\is_finite` / `\is_NaN` as value-level functions in `EacslFloat.v`). The bridge has no `Float32` theorems and its `Cop` arithmetic theorems are for 32-bit `int` only (no `Int64` versions). The `ClightBigstep` quantifier example covers the empty range only (no proved non-empty `Sloop` execution).
- Unfiled candidate: Part C observed `\initialized(p0 + (-2 .. -2))` passing live where the block-relative ground truth is false, because the runtime answers `\initialized` by address while `\valid` is base-aware. Since ACSL does not settle the value of `\initialized` on out-of-bounds locations, it is not filed; the shape is excluded from Part C and the decision is left to the owner.
- Defect #191 was found by Part C after the first nine issues were filed; the Part C generator now avoids its shape (as it avoids the other nine) so that a mismatch always signals a new defect.
