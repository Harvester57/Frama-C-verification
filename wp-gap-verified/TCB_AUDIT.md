# Trusted Computing Base Audit: `WpGap_core`

Stage 49 verifies the remaining formal verification gaps across Frama-C
35.0~~dev (Bromine, commit `438c6df4c2`) WP (`plugins/wp/src/`,
`plugins/wp/share/why3/frama_c_wp/`), Region (`plugins/region/src/`),
and Qed (`src/lib/qed/`). This file lists what the results rely on and
what they do not cover.

## 1. Proof Checker and Libraries

- Rocq 9.2.0 (`rocq-core`, `coq-core`), `rocq-stdlib` 9.2.0, `coq-flocq`
  4.2.2, `coq-compcert` 3.18, OCaml 5.5.2, Zarith 1.14 (Track B), built
  from [docker/Dockerfile.rocq](./docker/Dockerfile.rocq) with the exact
  same `RUN` layers before `LABEL` as every other Track B domain.
- The CompCert bridge ([rocq/WpGapCompCertBridge.v](./rocq/WpGapCompCertBridge.v))
  imports `compcert.lib.{Integers,Coqlib}` and
  `compcert.common.{AST,Values,Memdata,Memory}` directly; there is no
  manual CompCert mirror. It connects `WgWhy3MemBytes`, `WgCompilerLogic`,
  `WgTacticalsB`, and `WgMemFrontier` to upstream CompCert 3.18
  semantics (18 theorems).
- `zarith_shim.ml` is byte-identical to
  [../fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml)
  (checked by gate 1 of [rocq/verify.sh](./rocq/verify.sh)).

## 2. Axiom Audit

Gate 3 runs `Print Assumptions` on every `Theorem` and `Corollary` of
every `.v` file (172 theorems across 13 proof modules; `Extract.v`
declares none). The only axioms permitted are the four `Stdlib.Reals`
axioms (`ClassicalDedekindReals.sig_not_dec`,
`ClassicalDedekindReals.sig_forall_dec`,
`FunctionalExtensionality.functional_extensionality_dep`,
`Classical_Prop.classic`). Gate 3 partitions all 172 theorems into three
classes:

- `closed` (no axiom): 159 theorems (all core modules, `NegativeWitnesses.v`,
  `WpGapApi.v`, and 15 of the 18 CompCert bridge theorems);
- `reals` (`Stdlib.Reals` axioms only): 13 theorems (10 real-valued
  `cmath.mlw` theorems in [rocq/WgWhy3Math.v](./rocq/WgWhy3Math.v) and
  3 CompCert `Memory` load/store/alloc/free theorems in
  [rocq/WpGapCompCertBridge.v](./rocq/WpGapCompCertBridge.v));
- `reals_compcert` (CompCert `Events` parameters): 0 theorems.

There are zero custom axioms, zero `Admitted`, zero `admit`, and zero
top-level `Variable` / `Hypothesis` declarations (two `Section`-scoped
declarations are discharged at `End`).

## 3. Scope and Modeling Caveats

- **Area 1 (`WgWhy3Math.v`, `WgWhy3MemBytes.v`):**
  Proves all remaining unproved `cmath.mlw` lemmas (`abs_def`, `sqrt_0/1`,
  `sqrt_lin0/1`, `exp_sum_opposite`, `log2_increasing`, `log10_increasing`,
  `Pow_*`, `pow_from_int`, `Sin_asin`, `Cos_acos`) with sharp domain-guard
  audits, remaining `membytes_{le,be}.mlw` codec/init/read-after-write
  lemmas, `MemBytes.ml` `Admit` inconsistency audits (`encode_decode_*` /
  `encode_bounds_*` and `pointers_int_range` vs `addr_of_int_bijection`,
  classified `design` because SMT provers did not trigger them live), and
  the `#288` Typed `\from \nothing` root cause (`RefUsage.ml:751-766`,
  `Factory.ml:199`, `MemVar.ml:383`) plus `#427` (`RefUsage.ml:696`).
- **Area 2 (`WgSigmaLowering.v`, `WgCompilerLogic.v`, `WgWhy3Import.v`):**
  Formalizes `Sigma` chunk allocation, `Sigma.writes`, `Sigma.assigned`,
  `Sigma.merge`, and end-to-end VC-to-sequent lowering soundness
  (`sigma_lowering_sound`), plus verified vs `_upstream` models for `#423`
  (`Cvalues.subset`), `#424` (`LogicSemantics.Ppointer_comparable`),
  `#426` (`wpRTE` special-float status), `#428` (`Why3Import.lt_of_ts`
  recursive `Ddata`), `#429` (`driver.ml:61` `BOOLEAN -> A`), and
  model-only `Vset.ml:182,105` and `wpReached.ml:60-63`.
- **Area 3 (`WgSequent.v`, `WgTacticalsA.v`, `WgTacticalsB.v`):**
  Formalizes infinite-carrier (`Z`) FO sequents, all 11 remaining WP
  tacticals (`TacArray`, `TacBitrange`, `TacBitwised`, `TacChoice`,
  `TacCompound`, `TacFilter`, `TacInstance`, `TacNormalForm`, `TacRange`,
  `TacSequence`, `TacUnfold`), and `ProofScript` step-replay soundness.
  Refutes `#425` (`TacBitrange.ml:55,61,65` `F.p_any` vs `F.p_all`) and
  the 63-bit OCaml `1 lsl k` mask wrap (`TacBitwised.ml:16`, `design`).
- **Area 4 (`WgMemFrontier.v`, `WgCfgFrontier.v`):**
  Formalizes `Caveat` separation hypotheses (`#422` `MemoryContext.ml:284-290`
  omitting non-nullable separation when `nullable_args` is non-empty),
  dynamic `malloc`/`free` liveness (`\fresh`/`\allocable`/`\freeable`/
  `\dangling`, rejecting double-free and stack/global frees), full
  `Region` `Compound` range / `Z.gcd` cell / strict sub-range layout
  (`region/src/memory.ml:500-516`, `design`), unstructured `goto`-cycle
  termination via well-founded `Z` variants, and `__attribute__((constructor))`
  control-flow global-initializer retention soundness.
- **Model boundaries:**
  The Rocq models formalize the core semantic rules and extracted checkers
  rather than the full OCaml AST/UI/prover pipeline of Frama-C. Crash
  defects (`#427`, `#428`) are modeled via explicit access/registration
  invariants rather than OCaml runtime exceptions.

## 4. Extraction and OCaml Runtime

- [rocq/Extract.v](./rocq/Extract.v) extracts 48 `api_*` operations (33
  verified, 15 `_upstream`) to
  [rocq/extracted/wp_gap_core_rocq.ml](./rocq/extracted/wp_gap_core_rocq.ml)
  and
  [rocq/extracted/wp_gap_core_rocq.mli](./rocq/extracted/wp_gap_core_rocq.mli).
- Gate 4 verifies that a fresh offline extraction is byte-identical to
  the committed files and contains zero `Obj.magic`, zero `assert false`,
  zero `==`, zero mutable references, zero `Rdefinitions`, and zero
  `Classical`.
- `Z` and `positive` are extracted to Zarith through `zarith_shim.ml`;
  `nat` is extracted to OCaml `int` (only small indices/depths).
- Gate 5 compiles the extracted OCaml with `ocamlfind ocamlopt -package zarith`
  and runs smoke checks covering every verified vs `_upstream` pair.

## 5. Differential Campaign Trust Assumptions

- [diff/run_diff.sh](./diff/run_diff.sh) runs offline (`--network=none`)
  in `framac-dropin-src:local` (Frama-C 35.0~~dev, Alt-Ergo 2.6.4, Z3
  4.13.3, CVC5 1.1.2, gcc, clang).
- C99 ground truth requires gcc `-O0`/`-O2`, clang `-O0`/`-O2`, and gcc
  ASan+UBSan to agree byte-for-byte with zero sanitizer alarms.
- Every confirmed live defect (`#422`-`#429` and `#288` Typed) counts as
  reproduced only when both every reproducer and every paired control
  (plus all C99 execution witnesses) meet their expectations.
