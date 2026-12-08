# Trusted Computing Base Audit: `AcslTyping_core`

This audit covers `acsl-typing-verified/` (Stage 40), validated against
Frama-C 35.0~~dev (Bromine), git 438c6df4c2, in `framac-dropin-src:local`.

## 1. Proof Checker and Libraries

- **Rocq.** The Rocq 9.2.0 kernel checks every theorem in a clean offline
  `dune build -j 4` (gate 2 of [rocq/verify.sh](./rocq/verify.sh)). The image
  is [docker/Dockerfile.rocq](./docker/Dockerfile.rocq). Its Track B `RUN`
  layers are byte-identical to those of
  [../rte-verified/docker/Dockerfile.rocq](../rte-verified/docker/Dockerfile.rocq);
  only the `LABEL` differs.
- **Rocq libraries.** `rocq-stdlib` 9.2.0 provides `ZArith`, `QArith`, `List`,
  `Bool`, `Lia`, `Reals` and `Qreals`.
- **CompCert.** The model imports upstream `coq-compcert` 3.18 with no local
  mirror, in two places:
  - [rocq/AcslCoerce.v](./rocq/AcslCoerce.v) uses `compcert.lib.Floats`
    (`Float.from_parsed`, `Float32.from_parsed`) to round C decimal literals
    as C99 6.4.4.2 requires;
  - [rocq/AcslCompCertBridge.v](./rocq/AcslCompCertBridge.v) relates the model
    to `compcert.lib.Integers` (`Int`, `Int64`), `compcert.cfrontend.Cop`
    (`cast_int_int`) and `compcert.lib.Floats` (`Float.cmp`).
- **Flocq.** `coq-flocq` 4.2.2 provides `IEEE754.Binary`: `binary_float` and
  `B2R`. `bridge_q_of_binary_exact` proves that the exact rational `q_of_binary`
  used by the extracted code is the real `B2R` of the float.
- **Section hypotheses.** The only `Section` is the nested induction principle
  of `AcslUnify.v`, whose hypotheses are discharged at `End`. None of them is
  an axiom.

## 2. Axiom Audit

`Extract.v` runs `Print Assumptions` on every one of the 109 Theorems, and gate
3 parses each output block.

- 103 theorems are closed under the global context.
- 6 depend only on the Stdlib.Reals axioms `ClassicalDedekindReals.sig_not_dec`,
  `ClassicalDedekindReals.sig_forall_dec` and
  `FunctionalExtensionality.functional_extensionality_dep`:
  - `AcslCoerce.suffixed_literal_exact`
  - `AcslSame.is_same_literal_suffix`
  - `NegativeWitnesses.refute_buggy_numeric_coerce_inexact_literal`
  - `NegativeWitnesses.companion_numeric_coerce_inexact_literal_c_compare`
  - `AcslCompCertBridge.bridge_q_of_binary_exact`
  - `AcslCompCertBridge.bridge_literal_01_inexact`
- The first four compute through CompCert's `Float.from_parsed`. Its
  definition carries Flocq proof terms built in `R`, so the axioms enter
  through those proof terms, not through any statement about reals.
- No theorem depends on a CompCert `Events` parameter.
- Gate 3 enforces a class ceiling per file:
  - `AcslCoerce.v`, `AcslSame.v` and `NegativeWitnesses.v` may use `reals`;
  - the bridge may use `reals_compcert` but needs only `reals`;
  - every other file must be closed.
- Gate 1 rejects `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Abort` and
  top-level `Variable` / `Hypothesis` declarations.

## 3. Scope and Modeling Caveats

- **Abstraction level.** The model covers the algorithmic cores of the five
  target files and does not model the OCaml AST:
  - the smart constructors of `logic_const.ml`;
  - `constFoldTermToInt`, `numeric_coerce`, `is_same_behavior` and
    `merge_behaviors` in `logic_utils.ml`;
  - `is_same_term` / `is_same_predicate` and `expr_to_term` in
    `logic_utils.ml`, as soundness theorems on the model;
  - in `logic_typing.ml`: the polarity check of inductive definitions, the
    integral case of `implicit_conversion`, arithmetic promotion, cast
    elaboration, pointer subtraction, unification, name lookup and labels.
  Predicates and terms are small ASTs over integers. Identified predicates in
  contracts are abstracted by identifiers compared for equality.
- **Inductive definitions** are modeled for one unary predicate over
  integers, with cases quantified over one variable. The polarity rules are
  copied case by case from `check_horn_clause_pred` and
  `check_horn_clause_main`. Monotonicity, and hence the existence of the least
  fixpoint (impredicative Knaster-Tarski, axiom-free), is proved for the
  corrected checker.
- **Floats.** Only finite literals are modeled. `long double` is treated as
  `double`, as on the default machdep. The literal's exact value is a decimal
  `m * 10^e`, and `lit_denote` follows ACSL / WP `Cfloat.parse_literal`: an
  unsuffixed literal is exact, a suffixed one denotes its float. The
  correctness of CompCert's `Float.from_parsed` (round to nearest even) is
  trusted from CompCert.
- **Machine.** x86_64 / LP64, with `char` signed, as in the default Frama-C
  machdep.
- **Design witness.** `implicit_int_sign` (`int` to `unsigned long` accepted
  by the size rule) is a design assumption: the elaborated term carries the
  explicit cast, so WP is sound with respect to it. It was not filed.
- **Not modeled:**
  - the `logic_builtin.ml` signature table beyond the types of arithmetic
    operators;
  - `logic_env.ml` registration, beyond the lookup order;
  - the full `mk_cast_conf` table for sets, arrows and logic sum types;
  - the upstream unifier `partial_unif` itself: `AcslUnify.v` is a
    reference unifier with occurs check, and the absence of an occurs check
    upstream is an unprobed candidate;
  - `\lambda`, `\sum` and other binders beyond the quantifier-free `\let`
    substitution theorem. Quantifiers are given semantics but no
    substitution theorem.
  Section 3 of
  [../docs/PLAN_ACSL_TYPING_VERIFIED.md](../docs/PLAN_ACSL_TYPING_VERIFIED.md)
  lists the S1 and S2 audit findings for these parts. The live probes found no
  defect there.

## 4. Extraction and OCaml Runtime

- Gate 4 re-extracts
  [rocq/extracted/acsl_typing_core_rocq.ml](./rocq/extracted/acsl_typing_core_rocq.ml)
  (and `.mli`) and requires the result to be byte-identical to the committed
  files. It also requires no `Obj.magic`, `assert false`, `==`, mutable state,
  `Rdefinitions` or `Classical`.
- `Z`, `positive` and `N` are extracted to Zarith through
  [rocq/zarith_shim.ml](./rocq/zarith_shim.ml), which is byte-identical to
  [../fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml).
- No float shim is used. Flocq `binary_float` values are extracted as plain
  OCaml variants and computed with Zarith integers, so no native float takes
  part in the extracted code.
- Flocq's `BSN2B'` has an absurd `NaN` branch, excluded by its proof argument,
  that would otherwise extract to `assert false`. `Extract.v` replaces it with
  the same total `Extract Constant` used by `cil-verified` and
  `kernel-spec-verified`; it agrees with `BSN2B'` on every reachable input.
- Gate 5 compiles the extraction with `ocamlfind ocamlopt -package zarith` and
  checks the 47 `api_*` values (39 verified, 8 `_upstream`) against
  [rocq/AcslTypingApi.v](./rocq/AcslTypingApi.v). It then runs smoke tests
  that cover every defect.

## 5. Differential Campaign Trust Assumptions

- [diff/run_diff.sh](./diff/run_diff.sh) runs offline (`--network=none`) in
  `framac-dropin-src:local`.
- Part A trusts gcc and clang to agree with C99 on the oracle. They are
  cross-checked four ways (two compilers at two optimization levels) and under
  ASan / UBSan.
- Part B trusts the textual output of `frama-c -print`, `-wp`, `-eva` and
  `-report` (the checks are listed in [diff/live/manifest.json](./diff/live/manifest.json)).
- Part D loads an OCaml probe into the live kernel. The `_upstream` model
  functions are compared with the real `Logic_const` / `Logic_utils`
  functions, and the probe trusts Frama-C's OCaml API to expose the functions
  it calls.
