# Trusted Computing Base (TCB) Audit: `cil-clight-bridge` and `fc-certc`

This document gives an explicit, honest accounting of what is **machine-checked in Rocq 9.2** versus what **remains in the Trusted Computing Base (TCB)** when compiling a C99 program through `fc-certc`.

## 1. Machine-Checked in Rocq 9.2 (Outside the Bug Surface)

The following components are formally specified and proved in Rocq 9.2 (`rocq-core.9.2.0`) directly against upstream `coq-compcert.3.18` (`compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`) and `coq-flocq.4.2.2` with **0 `Admitted`** and **0 custom axioms** (audited in [rocq_report.json](./rocq/rocq_report.json)):

1. **ABI / `machdep` & Composite Layout Lockstep ([MachdepLockstep.v](./rocq/MachdepLockstep.v))**:
   - `check_machdep` and `check_composite_env` are proved sound directly against CompCert `Ctypes.sizeof`, `Ctypes.alignof`, and `Ctypes.field_offset` (`10` Theorems, `5` Lemmas; all `10` Theorems Closed under the global context).
   - Rejects `char` signedness drift, pointer-size/endianness mismatch, packed structs, and bit-fields.
2. **CIL <-> `Clight` Translation Validator ([CilClightValidator.v](./rocq/CilClightValidator.v), [ValidatorSoundness.v](./rocq/ValidatorSoundness.v))**:
   - Decidable validation of types, qualifiers (`volatile`), casts, expressions, lvalues, statements (including `SimplExpr` temporary hoisting and bijective alpha-renaming), globals, static initializers, functions, and whole programs.
   - Soundness proved directly against upstream `Clight.eval_expr`, `Clight.eval_lvalue`, and `ClightBigstep.exec_stmt`, culminating in `ValidatorSoundness.full_stack_ub_freedom_handoff` (`10` Theorems, `26` Lemmas).
3. **Post-Fixpoint Eva Invariant Verifier ([CertifiedEvaChecker.v](./rocq/CertifiedEvaChecker.v))**:
   - Decidable CFG post-fixpoint checker `check_cfg_fixpoint` over interval and pointer-bounds abstract states, proved inductive and alarm-free directly against `ClightBigstep` (`6` Theorems, `16` Lemmas).
   - For every function accepted by `CertifiedEvaChecker` (`5/30` showcase functions in [certc_report.json](./reports/certc_report.json)), Frama-C's Eva fixpoint engine, widening heuristics, and OCaml adapters are removed from the TCB for arithmetic/bounds safety.
4. **Adversarial Divergence Refutations ([NegativeWitnesses.v](./rocq/NegativeWitnesses.v))**:
   - `8` concrete CIL-vs-CompCert semantic divergences refuted with `16` Closed theorems (`refute_naive_*` and `validator_rejects_*`).
5. **CompCert 3.18 Verified Middle-End & Back-End**:
   - CompCert's Rocq-proved passes from `Clight` through RTL to x86-64 assembly (`ccomp`, `coq-compcert.3.18`).
6. **Unified Drop-In v4 Verified Frama-C Cores**:
   - The `25` Rocq-verified Frama-C cores wired into `frama-c-verified` (including `Rte_core`, `Fval_core`, `Ival_core`, `Cil_core`, `KernelSpec_core`, and all Track 1/2/3 domains).

## 2. Explicit Remaining Trusted Computing Base (TCB)

Every component below is **not** formally proved in Rocq and remains in the TCB. Each is kept small, auditable, and strictly bounded:

| Component | Path / Tool | Why It Remains in the TCB | Mitigation |
|---|---|---|---|
| **Rocq Kernel & OCaml Extractor** | `rocq-core.9.2.0`, `Extraction` | Standard proof-assistant kernel and extraction meta-theory | Audited `Print Assumptions` (0 unexpected axioms); 0 `Obj.magic`/`assert false`/`==`/mutable refs in extracted `.ml` |
| **OCaml Compiler & Zarith Shim** | `ocamlopt 5.5.2`, `zarith 1.14`, [zarith_shim.ml](./rocq/zarith_shim.ml) | Compiles extracted OCaml and maps Rocq `Z` to GMP `Z.t` | `zarith_shim.ml` (`121` LoC) is pure, stateless, and byte-identical to [fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml) |
| **Frama-C CIL Exporter Plugin** | [export_cil_sexp.ml](./fc_certc/export_cil_sexp.ml) | Serializes Frama-C's internal `Cil_types.file`, `Machine`, `Property_status`, and `Eva.Results` to JSON | Small, read-only, stateless plugin; directly inspects Frama-C AST and `UnspecifiedSequence` conflict lists |
| **CompCert `-dclight` Parser** | [parse_clight.ml](./fc_certc/parse_clight.ml) | Parses CompCert's textual `.light.c` dump into the extracted `Clight` representation | Pure recursive-descent parser with no CompCert fork; CompCert's `PrintClight` pretty-printer is also trusted to faithfully reflect internal `Clight` |
| **Validator Glue & Normalizer** | [cil_clight_validator.ml](./fc_certc/cil_clight_validator.ml) | Maps synchronized symbol names to positive `Z` IDs and performs structural normalization (right-associating sequences, eliding `__retres` wrapper, trailing `void` `return;`, array-to-pointer decay identity casts, local var declaration ordering, hoisting volatile loads) | Only provably semantics-preserving front-end representations are normalized; every semantic check (machdep, layout, signedness, casts, volatile, float bits, side effects, asm/goto) runs inside extracted Rocq `CilClightBridge_core` |
| **`fc-certc` Orchestrator** | [fc_certc.py](./fc_certc/fc_certc.py) | Invokes `frama-c-verified`, checks consolidated property gate, invokes `ccomp -dclight`, `cil_clight_validator.exe`, and `ccomp` | Fail-closed design: deletes any pre-existing output binary upfront and aborts on any non-zero exit or unproved property |
| **Frama-C Unverified OCaml Infrastructure** | `frama-c-verified` parser (`cabs2cil`), Eva fixpoint iterator (for functions outside `CertifiedEvaChecker`), kernel plumbing | Only the 25 verified cores are proved in Rocq; `cabs2cil` and the Eva worklist engine remain OCaml | `CertifiedEvaChecker` removes Eva's OCaml engine from the TCB on covered scalar CFG functions (`5/30` in showcase); `CilClightValidator` cross-checks post-`cabs2cil` output against CompCert `Clight` |
| **Why3 & Alt-Ergo (Optional `--wp`)** | `Why3 1.8.2`, `Alt-Ergo 2.6.4` | Trusted only when `--wp` is enabled to discharge ACSL functional contracts (modules `04` and `05`) | Disabled unless `--wp` is passed; WP mutual-induction `valid_under_hyp` cycles are accepted only when zero unproved leaf properties exist anywhere in the program |
| **CompCert Unverified Front-End & Assembler/Linker** | `ccomp` preprocessor, C parser (`cparser`), `SimplExpr`, system `as`/`ld`, `glibc` (`putchar`) | Stock CompCert 3.18 proves `Clight -> Asm`; parsing C to `Clight` and assembling/linking ELF binaries are outside CompCert's Coq proof | Note: the upstream `coq-compcert.3.18` opam package prints `version 3.17` in `ccomp -version`; both the opam package version and compiler banner are recorded verbatim in every Assurance Certificate |
| **External Function Specifications** | `/*@ terminates \true; exits \false; assigns \nothing; */ extern int putchar(int c);` | `extern` libc declarations have no C body to verify and are marked `Considered_valid` (`Extern`) | Strictly isolated to deterministic hex-digest output in the showcase harnesses; zero `extern` dependencies inside verified algorithmic cores |

## 3. Known Limitations & Scope Boundaries

- **`CertifiedEvaChecker` fragment**: Currently covers straight-line and bounded-loop scalar integer (`int32_t`) + pointer-bounds CFGs. Functions using floating-point arithmetic, nested struct pointers, or interprocedural calls fall back to Unified Drop-In v4's Eva analysis (which still executes verified `Ival_core`, `Fval_core`, `Rte_core`, and Track 1 verified domain cores, and is explicitly reported per-function as `"outside_fragment"` in every Assurance Certificate).
- **Packed structs, bit-fields, inline `asm`, `goto`, and unsequenced compound side effects**: Intentionally rejected fail-closed at `bridge_gate` (`BitfieldUnsupported`, `UnsupportedAsmOrGnuExt`, `ControlFlowMismatch`, `EvalOrderSideEffectHazard`) rather than approximated unsoundly.
- **CompCert `Events` parameters**: The `8` big-step semantics theorems in [ValidatorSoundness.v](./rocq/ValidatorSoundness.v) and [CertifiedEvaChecker.v](./rocq/CertifiedEvaChecker.v) inherit upstream CompCert 3.18's `2` standard event parameters (`Events.external_functions_sem`, `Events.inline_assembly_sem`) and `4` `Stdlib.Reals`/Classical axioms, matching the repository-wide Track B three-class assumption audit.
