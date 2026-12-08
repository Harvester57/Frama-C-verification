# Trusted Computing Base Audit: `EvaGlue_core`

Stage 36 models the top-level Eva glue of Frama-C `35.0~~dev (Bromine)` (git `438c6df4c2`): the `Alarmset` lattice, the `Eval` monads and alarm emission, the domain product, `Equality_domain.coop_eval` (issue #198), the `-eva-precision` meta-option, two diagnostics, and the invariants of the unverified drop-in adapters in `../dropin-integration/`. This file lists what the proofs trust and what they do not cover.

## 1. Proof Checker and Libraries

- Rocq 9.2.0 (`rocq-core`, `coq-core`, `rocq-stdlib` 9.2.0), Flocq 4.2.2 and CompCert 3.18 (`coq-compcert.3.18`), OCaml 5.5.2, Zarith 1.14. Everything comes from the image `eva-glue-rocq:local`, built from [Dockerfile.rocq](./docker/Dockerfile.rocq). Its `RUN` layers are identical to the other Track B stages.
- The CompCert bridge ([EvaGlueCompCertBridge.v](./rocq/EvaGlueCompCertBridge.v)) imports upstream `compcert.lib.{Integers,Maps}`, `compcert.common.{AST,Values,Memory,Events,Globalenvs}` and `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` directly. It uses no mirror.

## 2. Axiom Audit

`verify.sh` gate 3 checks one `Print Assumptions` per `Theorem` and `Corollary` (95 in total: 93 `Theorem` + 2 `Corollary`) and classifies each as follows:

- **Closed under the global context (82):** every theorem and corollary about the Alarmset lattice, the emission formulas, the #198 model, the parameters, the negative witnesses, the non-float adapter invariants, and the pure allocation bridge steps (`bridge_alloc_valid`, `bridge_alloc_step_matches`).
- **Stdlib Reals only (11):** `DropinAdapters.float_key_injective`, which goes through CompCert `Floats` and Flocq, and ten bridge theorems on `Mem` / `Cop` and their correspondence to `EvaEqualityCoop` / `EvaAlarmset`.
- **Reals plus the CompCert `Events` parameters (2):** `bridge_exec_cmp_live` and `bridge_exec_cmp_dangling_stuck`. They come from `ClightBigstep.exec_stmt`, which is mutually inductive with `eval_funcall` and `external_call`. They are confined to the bridge, and gate 6 rejects them in `NegativeWitnesses.v`.

There are zero `Admitted` and zero custom axioms. `Variable` and `Hypothesis` appear only inside `Section`s.

## 3. Scope and Modeling Caveats

- **Alarm semantics.**
  - An alarmset is interpreted over the set of concrete states that reach a program point. `V a` means some state violates the property of alarm `a`, and `W a` means every state does.
  - Soundness of a status means two things: `True` implies `~ V a`, and `False` implies `W a`.
  - `Unknown` is always sound. Precision is not specified.
- **Alarmset model.**
  - Maps are association lists, and only `find` semantics is proved.
  - The merge reproduces the normal-form rules of `alarmset.ml:112-132`, including the verbatim one-sided entries of `combine`.
  - `combine` on inconsistent inputs returns `all` in the model, where upstream calls `Self.fatal`. It is never reached on sound inputs (`combine_consistent`).
- **Emission formulas.**
  - They are modelled as written at `evaluation.ml:886` (compound expressions) and `evaluation.ml:1139-1153` (lvalues), and at `domain_product.ml:59-60`.
  - The rest of the forward evaluator (valuations, reductions, origins) is not modelled.
- **#198 model** ([EvaEqualityCoop.v](./rocq/EvaEqualityCoop.v)).
  - **Concrete side:** a collecting semantics over finite sets of straight-line states with block liveness. It has variables, address-of, copy, `free` and scope end, and no arithmetic or loops.
  - **cvalue:** modelled as exact on that set. This is the most favourable sound oracle, so the refutations do not depend on cvalue imprecision.
  - **Equality domain:** reduced to pairwise equalities between variables, with the upstream transfer behaviour. Copies add an equality, writes kill, scope end kills the dying variable, and `free` does nothing.
  - **`coop_eval`:** only its alarm component is modelled. The narrowed value is not, and the fix keeps it unchanged.
  - **Precision:** the model proves the fix sound, not precise. Returning `all` also drops the legitimate `Uninitialized` proofs of the equality domain: upstream `equality.c` gains 3 false `\initialized(p)` alarms, recorded as precision regressions in the patch validation report.
  - **Upstream model and native Eva:** the pairwise-copy model over-approximates the classes that native Eva keeps. On the Part C corpus it predicts 18 suppressions; native shows 13, all among them (43/48 programs agree). The refutations stand on their witness programs, which are all confirmed live.
  - **`-eva-precision`:** `refute_buggy_precision_enables_equality` is stated on the witness-1 program with the domain set of `-eva-precision 2`. The model has no state partitioning (`slevel`) or other tuning options.
- **CompCert bridge.**
  - CompCert does not model indeterminate pointer values, so copying a dangling pointer is defined there.
  - The bridge shows instead that every *use* of the freed block is undefined: loads fail, `Cop.sem_cmp` returns `None`, and `exec_stmt` has no execution. It defines an explicit correspondence `state_matches_mem` between CompCert `(temp_env, Mem.mem)` and `EvaEqualityCoop.cstate`, proves lockstep simulation for `Mem.alloc` / `Mem.free`, and proves end-to-end that `eq_coop_fixed` preserves dangling-pointer alarms on freed CompCert blocks (including `Mem.free_list` at function exit) while `eq_coop_upstream` suppresses them.
  - Block-scope lifetime (witness 2) has no Clight counterpart, since Clight frees locals at function exit. The callee-local live variant `bug_ret_local` is the matching case.
- **Parameters.**
  - Only the options that bear on alarm emission and the `-eva-precision` table are modelled.
  - `opt` records the `is_set` flag and the `previous` reference of `parameters.ml:1369-1392`, which is the root of #216. The verified `vprec_set` replaces the value comparison with an ownership flag.
- **Diagnostics.** Messages are modelled by their operator word (#217), and help texts by the options they reference (#218). String contents are not modelled.
- **Drop-in adapters** ([DropinAdapters.v](./rocq/DropinAdapters.v)).
  - The invariants are proved on abstract data types that mirror the OCaml glue: address views, interning tables, zones, `covers_base`, the fast path, the kernel record and constructor conversions, the hull abstraction and the rounding-mode stub protocol.
  - The OCaml glue itself (`dropin_glue.ml`, the four adapters, the kernel and engine patches) is not extracted from Rocq. Its conformance to these models was audited by reading the code line by line. The proof does not carry over to the OCaml.
  - The key-injectivity lemma of `verified_equality.ml:329-410` is proved only for float constants (bit-pattern keys, CompCert `Float.of_bits`) and lvalue keys (read-type tagging). The rest of the expression fragment, and the symbolic-locations encodings (`enc_exp`, `v_back`), remain assumptions of the adapters.
- **Symbolic locations.** `verified_symbolic_locs.ml:644,655` also returns `Alarmset.none` (mirroring upstream `symbolic_locs.ml:559,564`). This is safe only while every escape path reaches the core's `sl_remove_bases` on `free` or scope end. The live validation status of that assumption is recorded in [patch_validation_report.json](./patches/patch_validation_report.json).

## 4. Extraction and OCaml Runtime

- Extraction targets OCaml 5.5 with Zarith through [zarith_shim.ml](./rocq/zarith_shim.ml), which is byte-identical to `fval-verified`. Floats are not extracted, so no float shim is linked.
- Gate 4 checks that the fresh extraction is byte-identical to `extracted/` and contains no `Obj.magic`, `assert false`, `==`, mutable state, `Rdefinitions` or `Classical`.
- Gate 5 compiles the extracted code and checks that every `api_*` of [EvaGlueApi.v](./rocq/EvaGlueApi.v) is exported and exercised by the smoke test.

## 5. Differential Campaign and Patch Trust Assumptions

- **Live probe scope.** Diff Part D executes only `Eva__Alarmset`, the kernel warning defaults and the `-eva-precision` table against the extracted model. The emission formulas, the domain product and `coop_eval` are trusted to match the source through structural signatures, and are exercised end to end in Parts B and C.
- **Live runs.** They use `framac-dropin-src:local` (Frama-C `35.0~~dev (Bromine)`, git `438c6df4c2`) in `--network=none` containers. Alarm counts are the number of `[eva:alarm]` log lines, cross-checked against Eva's own summary line.
- **Ground truth.** C99 ground truth for copying or comparing a dangling pointer is the standard text (C99 6.2.4p2, 7.20.3.2), because sanitizers do not flag those uses. The use-after-free and use-after-scope dereference variants are checked with ASan / UBSan.
- **Patch validation.** The fix patch ([fix_198_and_adapters.patch](./patches/fix_198_and_adapters.patch)) is validated against the Track 1, engine and Track 2 cases of [../dropin-integration/](../dropin-integration/), run through the unified drop-in harness in [../dropin-integration/unified_patch/](../dropin-integration/unified_patch/). The patch only changes `verified_equality.ml` and its `NOTES.md`. It does not touch `verified_taint.ml`, so the engine overlay patch still applies.
