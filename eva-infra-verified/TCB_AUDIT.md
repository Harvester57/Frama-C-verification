# Trusted Computing Base Audit: `EvaInfra_core`

This audit documents every component trusted by [`./README.md`](./README.md), together with explicit scope and modeling caveats.

## 1. Proof Checker and Libraries

- Rocq `9.2.0` (`rocq-core`, `coq-core`) and `rocq-stdlib 9.2.0`.
- `coq-flocq 4.2.2` and `coq-compcert 3.18` used read-only (`compcert.lib.{Coqlib,Maps,Integers,Floats}`, `compcert.common.{AST,Values,Memdata,Memory,Globalenvs,Events}`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`), with zero manual CompCert mirrors.
- Sibling theories `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `ModelVerified` ([`../ival-verified/rocq/IvalSpec.v`](../ival-verified/rocq/IvalSpec.v) through [`../model-verified/rocq/MemoryZone.v`](../model-verified/rocq/MemoryZone.v)), compiled read-only from source by [`./rocq/verify.sh`](./rocq/verify.sh).
- Container image [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq), whose `RUN` layers before `LABEL` match [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq).

## 2. Axiom Audit

Gate 3 of [`./rocq/verify.sh`](./rocq/verify.sh) parses `Print Assumptions` for every `Theorem` (`107`/`107`):

- **Closed under the global context**: `100` theorems (every single theorem of [`./rocq/EvaAstSpec.v`](./rocq/EvaAstSpec.v), [`./rocq/EvaAutomata.v`](./rocq/EvaAutomata.v), [`./rocq/EvalTypWiden.v`](./rocq/EvalTypWiden.v), [`./rocq/ResultsQueries.v`](./rocq/ResultsQueries.v), [`./rocq/BuiltinsDispatch.v`](./rocq/BuiltinsDispatch.v), [`./rocq/EvaInfraApi.v`](./rocq/EvaInfraApi.v), and [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v), plus `11` theorems of [`./rocq/EvaInfraCompCertBridge.v`](./rocq/EvaInfraCompCertBridge.v)).
- **Stdlib.Reals-only** (`ClassicalDedekindReals.*`, `FunctionalExtensionality.functional_extensionality_dep`, `Classical_Prop.classic`, brought in via Flocq/CompCert `Floats` and `Integers`): `5` theorems, all in [`./rocq/EvaInfraCompCertBridge.v`](./rocq/EvaInfraCompCertBridge.v).
- **Stdlib.Reals + CompCert `Events` parameters** (`Events.external_functions_sem`, `Events.inline_assembly_sem`, brought in via `ClightBigstep.exec_stmt`): `2` theorems, all in [`./rocq/EvaInfraCompCertBridge.v`](./rocq/EvaInfraCompCertBridge.v).
- **Custom axioms / `Admitted`**: `0` / `0`. Gate 1 rejects `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context`, and `Abort` across all `.v` files.

## 3. Scope and Modeling Caveats

- **Model vs. OCaml source**: The Rocq proofs verify the faithful formal model of the 15 upstream Eva infrastructure modules, not Frama-C's raw OCaml AST directly. Correspondence with Frama-C `34.0~beta` is established empirically by the 5-part differential suite ([`./diff/run_diff.sh`](./diff/run_diff.sh)): direct OCaml API calls (`Eva__Eva_ast`, `Eva__Eval_typ`, `Eva__Widen`, `Eva__Results`, `Eva__Eva_results`, `Eva__Red_statuses`), C99 CLI reproducers + controls for all `14` confirmed defects (`#140`..`#153`), and `30` seeded C99 programs.
- **AST & CFG scope**: [`./rocq/EvaAstSpec.v`](./rocq/EvaAstSpec.v) models the tagged expression/lvalue/type/qualifier core, `normalize_condition`, `const_fold`, `Build.field`, `Build.lval`, and `deps_of_exp`. CIL front-end lowering (`cabs2cil`) and OCaml hash-table memoization (`ConversionToCil`) are outside the Rocq TCB. [`./rocq/EvaAutomata.v`](./rocq/EvaAutomata.v) formalizes WTO vertex priority, Bourdoncle index differences, back-edge characterization, and block scope balance; Bourdoncle's full SCC discovery algorithm inside Frama-C's `Interpreted_automata` is not re-proved.
- **Floating-point rounding**: In [`./rocq/EvaAstSpec.v`](./rocq/EvaAstSpec.v), integer-to-binary32 single vs. double rounding is modeled on exact integer significand shifts (closed under the global context), and [`./rocq/EvaInfraCompCertBridge.v`](./rocq/EvaInfraCompCertBridge.v) proves exact bit-level agreement (`1518338049` vs. `1518338048`) directly on upstream CompCert `3.18` `Float32.of_long` and `Float.to_single (Float.of_long _)`.
- **Widening & annotations**: [`./rocq/EvalTypWiden.v`](./rocq/EvalTypWiden.v) verifies widening threshold ordering, next-threshold soundness, `Error_Top`-safe dynamic base lookup, and codec round-trip injectivity. Global convergence speed of Eva's fixpoint iterator and syntactic AST visitor heuristics in `widen_visitor` are precision properties outside soundness scope.
- **Results, Red statuses, and Builtins**: [`./rocq/ResultsQueries.v`](./rocq/ResultsQueries.v) and [`./rocq/BuiltinsDispatch.v`](./rocq/BuiltinsDispatch.v) abstract Frama-C's mutable `State_builder` tables and `Property_status` consolidation graphs as explicit functional state transitions; concurrency, project switching, and marshaling/unmarshaling are not modeled.

## 4. Extraction and OCaml Runtime

- Gate 4 enforces zero `Obj.magic`, zero `assert false`, zero physical equality (`==`), and zero mutable state (`ref`, `:=`, `mutable`) in [`./rocq/extracted/eva_infra_core_rocq.ml`](./rocq/extracted/eva_infra_core_rocq.ml), and verifies byte-for-byte identity against a fresh Rocq extraction.
- [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) is verified byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) and runs on Zarith `1.14` and OCaml `5.5.2`.

## 5. Differential Suite Trust Assumptions

- Concrete C99 ground truth requires byte-for-byte agreement across `gcc -O2`, `gcc -O0`, `clang -O2`, `clang -O0` (`-std=c99 -Wall -Wextra -Werror`) and a clean `clang -fsanitize=address,undefined -fno-sanitize-recover=all` execution.
- Frama-C log parsing and OCaml probe execution ([`./diff/diff_driver.py`](./diff/diff_driver.py), [`./diff/diff_probe.ml`](./diff/diff_probe.ml)) run completely offline (`--network=none`) inside `framac-analysis:latest`.
