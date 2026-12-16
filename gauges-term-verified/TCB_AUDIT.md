# Trusted Computing Base Audit: `GaugesTerm_core`

This audit documents what is proved mechanically in Rocq, what is trusted at the extraction and CompCert boundaries, and what is checked by the differential oracle for [`./README.md`](./README.md).

---

## 1. Rocq Proof and Axiom Boundary

### 1.1 Toolchain and Dependencies

`GaugesTerm_core` builds on the unified Track B base image ([`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq), sharing an identical pre-`LABEL` prefix with [`../gauges-verified/docker/Dockerfile.rocq`](../gauges-verified/docker/Dockerfile.rocq)): Rocq `9.2.1`, Flocq `4.2.2`, upstream `coq-compcert.3.18`, OCaml `5.5.2`, and Zarith `1.14`.

The theory `GaugesTermVerified` ([`./rocq/dune`](./rocq/dune)) links directly to the sibling theories `HptmapVerified`, `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `GaugesVerified` ([`../gauges-verified/README.md`](../gauges-verified/README.md)) with zero duplicated gauge or interval definitions and zero manual CompCert mirrors.

### 1.2 Proof Modules

| File | Theorems | Lemmas | Role |
| :--- | ---: | ---: | :--- |
| [`./rocq/TermTypes.v`](./rocq/TermTypes.v) | 19 | 54 | Verdict lattice, WTO trees, `Gauges_core` bound extraction, Nonterm-first loop classifier, call-graph acyclicity |
| [`./rocq/TermWTO.v`](./rocq/TermWTO.v) | 25 | 30 | Constructive lexicographic WTO well-foundedness, `wto_step_rank_Z`, acyclic interprocedural composition, function verdicts, ACSL variant emitter |
| [`./rocq/TermApi.v`](./rocq/TermApi.v) | 26 | 0 | Non-dependent OCaml-facing `api_term_*` facade (`15` ops) and closed soundness wrappers |
| [`./rocq/TermCompCertBridge.v`](./rocq/TermCompCertBridge.v) | 22 | 3 | Direct bridge to upstream CompCert `3.18` `Smallstep` / `Clight` / `ClightBigstep` |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 18 | 6 | Six negative/positive soundness witness pairs (`W1`–`W6`) |

Every theorem and lemma in `TermTypes.v` (`73`), `TermWTO.v` (`55`), `TermApi.v` (`26`), and `NegativeWitnesses.v` (`24`), plus `14` pure statements in `TermCompCertBridge.v` (`192` of `203` total audited statements), is `Closed under the global context` via `Print Assumptions` in [`./rocq/Extract.v`](./rocq/Extract.v). The remaining `11` statements in [`./rocq/TermCompCertBridge.v`](./rocq/TermCompCertBridge.v) (`1` Reals-only, `10` Reals plus CompCert `Events` parameters) inherit only the four standard `Stdlib.Reals` axioms required by CompCert's `Cop` / `Clight` semantics and CompCert's two `Events` parameters (`Events.external_functions_sem`, `Events.inline_assembly_sem`). Zero custom axioms, zero unexpected axioms, and zero `Admitted` exist anywhere in `GaugesTermVerified`.

### 1.3 CompCert `3.18` Smallstep Bridge Boundary

[`./rocq/TermCompCertBridge.v`](./rocq/TermCompCertBridge.v) imports upstream `compcert.common.Smallstep`, `compcert.common.Events`, `compcert.common.Values`, `compcert.lib.Integers`, and `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` directly.

What is proved:
- Any reachable invariant `Inv` preserved by `Smallstep` silent transitions with a strictly decreasing measure into a well-founded relation refutes `Smallstep.forever_silent`, `Smallstep.forever_silent_N`, `Smallstep.forever`, and `Smallstep.forever_N` (instantiated on `Clight.step1`, `Clight.step2`, `Clight.semantics1`, and `Clight.semantics2`).
- Linking `GaugesCompCertBridge.bridge_gamma` and `GaugesTypes.gamma_gstate` to `extract_loop_bound`, `classify_loop_verdict`, and `emit_loop_variant` refutes infinite silent execution (`clight_gauges_bounded_no_forever`) under the lexicographic triple `(call_rank, wto_step_rank bounds counters, intra_step_rank)`.

What remains in the modelling boundary (trusted when applying the bridge to a Frama-C plugin):
- That the Frama-C host adapter correctly builds the WTO partition (`wto_partition`), call-graph adjacency (`cg_graph`), `head_reachable` / `all_exits_unreachable` (`Nonterm`) flags, and `overflow_tainted` flag from Eva's analysis results.
- That C executions satisfy UB-freedom assumptions (signed overflow alarms are captured by `overflow_tainted`; unsigned wraparound and aliasing are tracked soundly by Eva/Gauges).

---

## 2. OCaml Extraction and Zarith Trust Boundary

- [`./rocq/Extract.v`](./rocq/Extract.v) extracts `gauges_term_core_rocq.{ml,mli}` (`14` Frama-C-facing operations); [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) shares the exact same `114` Zarith directives and extracts `gauges_term_diff_rocq.{ml,mli}` (`28` harness roots, containing every definition of `gauges_term_core_rocq` verbatim).
- [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) is byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) (verified by `verify.sh` and [`./tests/test_gauges_term_verified.py`](./tests/test_gauges_term_verified.py)).
- Integer types `Z`, `N`, and `positive` extract to unbounded Zarith integers (`Zarith_shim.z`), preserving the exact unbounded-counter invariant of Witness `W1` (zero modulo-`2^32`/`2^64` counter truncation).
- `nat` extracts to OCaml `int` (`0`, `Stdlib.succ`); the computable step-ranking APIs (`api_term_wto_step_rank`, `api_term_wto_max_steps`) operate directly in `Z` so large loop bounds never construct unary `nat` values at runtime.
- Extraction hygiene enforces zero `Obj.magic`, zero `assert false`, zero physical equality (`==`), and zero mutable references (`ref`, `:=`) in committed extracted `.ml`/`.mli` files.
- Trusted components: the Rocq `9.2.1` kernel and OCaml extractor, upstream `coq-compcert.3.18` definitions, `ocamlopt`, Zarith/GMP, and [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml).

---

## 3. Differential Oracle and Verification Harness

- [`./diff/c99_term_oracle.c`](./diff/c99_term_oracle.c), [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), and [`./tests/test_gauges_term_verified.py`](./tests/test_gauges_term_verified.py) are checking tools outside the Rocq proof TCB: a defect in them could miss a regression in the extracted code or glue, but cannot falsify any Rocq theorem.
- [`./diff/run_diff.sh`](./diff/run_diff.sh) validates 4-way compiler agreement (`gcc -O0/-O2`, `clang -O0/-O2`, plus `clang` ASan+UBSan), exercises all `15` `api_term_*` operations, verifies all `6` `W1`–`W6` negative witness contrasts, verifies concrete iteration counts (`0 <= k <= M`), ACSL variant non-negativity/decrease, nested WTO `wto_step_rank` strict decrease, live Frama-C `-eva -eva-domains gauges -nonterm` checks, and `0 / 30` false `TV_Terminates` across all `30` adversarial non-terminating controls.
