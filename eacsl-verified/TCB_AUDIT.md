# Trusted Computing Base Audit: `Eacsl_core`

Scope: [`./rocq/`](./rocq/) (Rocq development, extraction) and [`./diff/`](./diff/) (differential campaign) of Stage 33, checked against Frama-C `35.0~~dev (Bromine)` (git `438c6df2c`). Numbers below are those of [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

## 1. Proof Checker and Libraries

- Rocq 9.2.0 (`rocq-core`, `coq-core`, `rocq-stdlib` 9.2.0), Flocq 4.2.2, CompCert 3.18 (`coq-compcert`), OCaml 5.5.2, Zarith 1.14, installed by [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq), whose `RUN` layers before `LABEL` are identical to the other Track B stages.
- The bridge imports CompCert directly (`compcert.lib.{Integers,Floats}`, `compcert.common.{Values,Memdata,Memory,Events,Globalenvs}`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`); there is no mirrored CompCert definition. `Float.cmp`, `Float.compare` and `Float.of_bits` are made `Local Transparent` in Section 2 of [`./rocq/EacslCompCertBridge.v`](./rocq/EacslCompCertBridge.v) to compute with them; no definition is changed.

## 2. Axiom Audit

- Gate 1 rejects `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context` and `Abort` in comment-stripped sources; 0 found.
- Gate 3 prints the assumptions of all 144 Theorems ([`./rocq/Extract.v`](./rocq/Extract.v)) and accepts three classes only: 120 closed under the global context; 19 depending on the four Stdlib.Reals axioms (`ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `FunctionalExtensionality.functional_extensionality_dep`, `Classical_Prop.classic`), reached through Flocq's real-number specifications; 5 depending on these plus CompCert's `Events.external_functions_sem` and `Events.inline_assembly_sem`, all in the `ClightBigstep` examples of the bridge. Unexpected axioms: none.
- Per-file ceilings: `EacslTypes`, `EacslTyping`, `EacslMemory`, `EacslTranslate` are closed; `EacslFloat`, `EacslApi` (one identity theorem through Flocq's bit conversions) and `NegativeWitnesses` may use the Reals axioms; only `EacslCompCertBridge` may use the `Events` parameters. The 57 Lemmas are not printed; every Theorem depending on them is.

## 3. Scope and Modeling Caveats

- The ACSL fragment is integer-valued: terms over `Z`, conditional terms, `\let`, dereference of `int`-sized objects; predicates with connectives, bounded `\forall` / `\exists` over `integer`, and the memory predicates. Real-number terms are covered by [`./rocq/EacslFloat.v`](./rocq/EacslFloat.v) (comparisons, literals, truncation), not by the translation of [`./rocq/EacslTranslate.v`](./rocq/EacslTranslate.v).
- The semantics are 3-valued; an undefined term (division by zero, negative shift count, invalid dereference) makes the RTE guard abort, which is what the verified translation produces (`rac_undefined_aborts`).
- Pointers are byte addresses without provenance. `sem_valid` and `sem_initialized` answer by address: a range must lie in one live block. The live runtime answers `\valid` relative to the pointer's base but `\initialized` by address only; Part C therefore draws `\initialized` ranges inside the array (a range starting before it would observe a neighbouring stack object). Whether ACSL gives `\initialized` a value on out-of-bounds locations was not settled and is not claimed as a defect.
- The upstream models reproduce the observed behavior of each defect, not the whole upstream algorithm. The quantifier counter rule (`counter_itv`: bounds widened to `h + 2`, joined with the binder kind) is calibrated on the live probes (`long long` on `0 .. 10`, `int` on `INT_MAX - 1 .. INT_MAX`, `long long` and `unsigned long long` near the 64-bit maximum) and is checked against the live reproducer and control of every defect in Part E. `itv_rem_upstream` over-approximates `Ival.c_rem`; Part D checks that both give the same C type on 1,502 interval pairs.
- `c_read_decimal` (the C compiler reading a decimal constant) is a correctly rounded division only when numerator and denominator are below `2^53`; it is used on the witnesses only, whose printed constants satisfy this. Part D compares `api_print_g12` with the live `Floating_point.pretty` on 2,009 doubles.
- The shadow-memory model abstracts the address mapping to an offset (`shadow_of`); the live campaign shows that the mapping does not preserve alignment (an 8-aligned `long long` reaches an odd shadow address), so the specification requires accesses to be defined at every address.
- Not modeled in the embedded syntax: `\at` and label environments, float and rational terms, `\freeable`, `\dangling`, `\is_finite`, `\is_NaN` (the last four exist as runtime queries or value-level functions only). The `Cop` bridge covers 32-bit `int` (no `Int64` theorems) and there is no `Float32` bridge.
- `ClightBigstep` results are worked examples with explicit hypotheses on the temporary environment; there is no general simulation between the IR of [`./rocq/EacslTranslate.v`](./rocq/EacslTranslate.v) and Clight.

## 4. Extraction and OCaml Runtime

- Extraction uses the Zarith mapping of the other stages ([`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), [`./rocq/float_shim.ml`](./rocq/float_shim.ml), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c)), byte-identical to `fval-verified/rocq` (gate 1). The `Extract Inductive` / `Extract Inlined Constant` directives are trusted.
- Gate 4 checks the fresh extraction against the committed files (byte-identical, LF, ASCII) and rejects `Obj.magic`, `assert false`, `==`, `ref`, `:=`, `mutable`, `Rdefinitions` and `Classical`; gate 5 compiles it with OCaml 5.5.2 and Zarith, checks the 65-value interface against [`./rocq/EacslApi.v`](./rocq/EacslApi.v) and runs the smoke test.
- Floats are extracted as Flocq's inductive `binary_float`; operations run on the extracted Flocq code, not on hardware floats.

## 5. Differential Campaign Trust Assumptions

- Both campaigns run offline (`--network=none`) in ephemeral containers created with `docker create`, fed with `docker cp`, and removed with `docker rm -f`; no bind mount.
- Ground truth: the C99 oracle (4-way byte-identical, gcc ASan+UBSan clean), exact Python big-integer evaluation for Part C, and hand-checked ACSL truth for each reproducer header. clang sanitizers are unavailable in `framac-dropin-src:local`; gcc's are used.
- `e-acsl-gcc` is not installed in the image; [`./diff/run_diff.sh`](./diff/run_diff.sh) copies it from the source tree (`plugins/e-acsl/scripts/e-acsl-gcc`) and links `libeacsl-dlmalloc.a` from the installed `frama-c-e-acsl` library, with `--e-acsl-share` pointing at the installed share directory.
- Live classification: `crash` requires `Unexpected error` or `Failure:` from Frama-C; `miscompile` requires the `e-acsl-gcc` message "fail to compile/link instrumented code"; `ub` is SIGFPE or SIGSEGV; `ubsan` a UBSan report with exit 0; annotations that E-ACSL reports as not supported are counted separately (none in Part C).
- Part C excludes the shapes of the ten defects and the warned constructs so that every mismatch would be a new finding; defect #191 was found before that exclusion was added.
