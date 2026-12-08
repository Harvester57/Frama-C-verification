# Trusted Computing Base Audit: `Parser_core`

This audit covers `parser-verified/` (Stage 45), validated against Frama-C
35.0~~dev (Bromine), commit `438c6df4c2`, in `framac-dropin-src:local`.

## 1. Proof Checker and Libraries

- **Rocq.** The Rocq 9.2.0 kernel checks all 11 modules in a clean offline
  `dune build -j 4` (gate 2 of [rocq/verify.sh](./rocq/verify.sh)). The image
  is [docker/Dockerfile.rocq](./docker/Dockerfile.rocq). Its Track B `RUN`
  layers before `LABEL` are byte-identical to those of
  [../acsl-typing-verified/docker/Dockerfile.rocq](../acsl-typing-verified/docker/Dockerfile.rocq)
  and
  [../rte-verified/docker/Dockerfile.rocq](../rte-verified/docker/Dockerfile.rocq).
- **Rocq libraries.** `rocq-stdlib` 9.2.0 provides `ZArith`, `QArith`, `List`,
  `Bool`, `Lia`, `Lra`, `Reals`, and `Qreals`.
- **CompCert.** Upstream `coq-compcert` 3.18 is imported directly with zero
  local mirrors exclusively in
  [rocq/ParserCompCertBridge.v](./rocq/ParserCompCertBridge.v):
  - `compcert.lib.{Coqlib,Maps,Integers,Floats}` (`Int`, `Int64`,
    `Float.from_parsed`, `Float32.from_parsed`)
  - `compcert.common.{AST,Values,Memory}`
  - `compcert.cfrontend.{Ctypes,Cop}` (`sizeof`, `typeconv`,
    `sem_binary_operation`, `Tpointer`, `Tfunction`)
- **Flocq.** `coq-flocq` 4.2.2 (`Flocq.Core.Core`, `Flocq.IEEE754.Binary`)
  grounds exact rational values of decimal and hexadecimal C99 floating-point
  literals via `B2R`.
- **Section hypotheses.** Zero `Section`-scoped `Variable` or `Hypothesis`
  declarations exist in any `.v` file; gate 1 rejects all top-level axioms,
  parameters, conjectures, aborts, and `Admitted` proofs.

## 2. Axiom Audit

[rocq/Extract.v](./rocq/Extract.v) executes `Print Assumptions` on every one of
the 211 top-level `Theorem` declarations across the 10 proof modules, and gate
3 of [rocq/verify.sh](./rocq/verify.sh) parses and enforces a strict per-file
assumption ceiling:

- **204 / 211 theorems** are strictly `Closed under the global context` (all
  theorems of `ParserTypes.v`, `CLexerCore.v`, `LexerhackEnv.v`,
  `CParserCore.v`, `LogicPreprocess.v`, `LogicLexerCore.v`,
  `LogicParserCore.v`, `NegativeWitnesses.v`, and `ParserApi.v`, plus 22 of 29
  theorems in `ParserCompCertBridge.v`).
- **7 / 211 theorems** (all in `ParserCompCertBridge.v`) depend solely on the
  standard `Stdlib.Reals` allowlist (`ClassicalDedekindReals.sig_not_dec`,
  `ClassicalDedekindReals.sig_forall_dec`,
  `FunctionalExtensionality.functional_extensionality_dep`,
  `Classical_Prop.classic`):
  - `ParserCompCertBridge.bridge_q_of_binary_b2r`
  - `ParserCompCertBridge.bridge_hex_float_0x1_8p1_exact`
  - `ParserCompCertBridge.bridge_dec_float_0_5_exact`
  - `ParserCompCertBridge.bridge_dec_float_0_1_inexact`
  - `ParserCompCertBridge.bridge_eval_c_cop_sem_div`
  - `ParserCompCertBridge.bridge_eval_c_cop_sem_mod`
  - `ParserCompCertBridge.bridge_eval_c_cop_sem_bitwise`
- **0 / 211 theorems** depend on CompCert `Events` parameters
  (`Events.external_functions_sem`, `Events.inline_assembly_sem`).
- **0 unexpected axioms** across the entire development.

## 3. Scope and Modeling Caveats

- **Abstraction level.** The Rocq development models the core lexing,
  preprocessing, scope-tracking, precedence/associativity, disambiguation,
  clause-merging, and contract-attachment algorithms of the 8 upstream files
  (`clexer.mll`, `cparser.mly`, `logic_preprocess.mll`, `logic_lexer.mll`,
  `logic_parser.mly`, `errorloc.ml`, `lexerhack.ml`, `parse_env.ml`) using
  byte strings (`list Z` with bytes in `0..255`), total finite-state scanners,
  recursive-descent precedence parsers, and functional scope stacks.
- **Menhir & OCamllex runtime.** The OCamllex DFA engine and Menhir LR(1)
  table generator in Frama-C are external to Rocq. Zero unresolved Menhir
  conflicts were confirmed (`cparser.conflicts` and `logic_parser.conflicts`
  are 0 bytes in the upstream build), and all 11 discovered live defects stem
  from semantic actions, regex rules, sentinel encoding, or imperative
  side-effecting state modeled directly in Rocq and cross-checked in-process
  against live Frama-C in Part D of [diff/run_diff.sh](./diff/run_diff.sh).
- **Machine model.** CompCert bridge theorems assume LP64 x86_64 (`sizeof(char) = 1`,
  `sizeof(int) = 4`, `sizeof(long) = 8`), matching Frama-C's default machdep.
- **Not modeled:** full GNU inline assembly syntax, C23 attributes, and full
  OCaml `Cabs` AST node location metadata beyond line/filename directive
  tracking.

## 4. Extraction and OCaml Runtime

- Gate 4 of [rocq/verify.sh](./rocq/verify.sh) re-extracts
  [rocq/extracted/parser_core_rocq.ml](./rocq/extracted/parser_core_rocq.ml)
  and
  [rocq/extracted/parser_core_rocq.mli](./rocq/extracted/parser_core_rocq.mli)
  from scratch in a temporary build directory and checks byte-for-byte
  equality with the committed files.
- Gate 4 confirms zero occurrences of `Obj.magic`, `assert false`, physical
  equality (`==`), mutable references (`ref`, `:=`, `mutable`), `Rdefinitions`,
  or `Classical` in extracted OCaml.
- Integer arithmetic (`Z`, `positive`, `N`) extracts to Zarith 1.14 via
  [rocq/zarith_shim.ml](./rocq/zarith_shim.ml), which gate 1 verifies is
  byte-identical to
  [../fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml).
- No float shim is needed: `ParserCompCertBridge.v` is not extracted, and all
  93 extracted `api_*` functions operate strictly on total algebraic data types
  and `Zarith_shim.z`.

## 5. Differential Validation TCB

- [diff/run_diff.sh](./diff/run_diff.sh) runs completely offline
  (`--network=none`) inside `framac-dropin-src:local` (Frama-C 35.0~~dev,
  GCC 14.2.0, Clang 19.1.7, OCaml 5.5.2) and writes
  [diff/diff_report.json](./diff/diff_report.json).
- Part A validates ground truth via 4-way byte-identical C99 execution plus
  ASan+UBSan; Part B confirms 11/11 live defects with controls; Part C checks
  40 seeded programs 3-way (C99 oracle / extracted OCaml / live Frama-C); Part
  D invokes Frama-C kernel parsing functions directly in-process via
  `-package frama-c.kernel`; Part E replays all 95 oracle lines, 11 witnesses,
  19,100 sweep checks, 12/12 mutants, and 93/93 exported `api_*` operations.
- Gate 6 of [rocq/verify.sh](./rocq/verify.sh) cross-checks all 11 `WITNESS`
  entries of [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v) against
  `diff/diff_report.json` and records zero unbacked warnings (`notes: []`) in
  [rocq/rocq_report.json](./rocq/rocq_report.json).
