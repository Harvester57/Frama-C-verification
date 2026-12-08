# Verification Plan: `Cil_core` (`cil-verified/`)

## 1. Objective

Formally verify the Frama-C CIL front end core against upstream CompCert `3.18` (`Integers`, `Floats`, `Values`, `Memory`, `Ctypes`, `Cop`, `Clight`, `ClightBigstep`) on unified Track B (`Rocq 9.2.0`, `Flocq 4.2.2`, `CompCert 3.18`, `OCaml 5.5.2`, `Zarith 1.14`), extract it to OCaml, and run a live differential, C99 oracle and bug-hunting campaign against Frama-C `35.0~~dev (Bromine)` (git `438c6df4c2`):

1. C99 typing: integer kinds and ranks, promotions, usual arithmetic conversions, literal types, conversions, cast elision (`ast_types.ml`, `machdep.ml`, `cil.ml`).
2. Layout: struct, union, array and bit-field layout on `x86_64` and `x86_32` (`cil.ml` `bitsSizeOf`, `bitsOffset`, `bytesAlignOf`).
3. Constant folding: `Cil.constFold`, `Cil.constFoldBinOp`, condition expressions of `cabs2cil.ml`, floating-point literals (`typed_float.ml`).
4. Initializers: designated initializers, union initializers, VLA `sizeof` (`cabs2cil.ml`).
5. `substitute_const_globals.ml` (`-constfold`).

## 2. Module Decomposition

All modules under [`../cil-verified/rocq/`](../cil-verified/rocq/) stay below 1,200 lines:

1. `CilTypes.v`: machdeps, kinds, conversions, promotions, usual arithmetic conversions, literal types, `need_cast`.
2. `CilConstFold.v`: strict evaluation with undefined behavior, verified folder (`const_fold_sound`, `const_fold_preserves_ub`), condition expressions, faithful upstream folder.
3. `CilFloatFold.v`: integer-to-`float` folding, hexadecimal `float` literals, `_Bool` conversion, against CompCert `Floats`.
4. `CilLayout.v`: layout with bit-fields (`layout_no_overlap`, `layout_aligned`, `struct_size_covers`), measured gcc facts, upstream layout.
5. `CilInit.v`: designated initializers, unions, `const` substitution (`subst_sound`), VLA `sizeof`.
6. `CilApi.v`: 47 flat extractable operations (36 verified + 11 `_upstream`).
7. `CilCompCertBridge.v`: direct CompCert bridge with `ClightBigstep.exec_stmt` worked examples.
8. `NegativeWitnesses.v`: `WITNESS` catalogue with paired refutations.
9. `Extract.v`: assumption audit of every Theorem and extraction.

## 3. Live Defects Refuted and Reproduced

Hunting covered hand-written probes of every modeled subsystem, the C99 oracle, the Part D probe of the kernel functions on both machdeps, and the seeded Part C campaign. Confirmed defects (GitHub issues on `Harvester57/Frama-C-verification`, labels `bug`, `upstream-pending`, and `soundness` where marked; line numbers at git `438c6df4c2`):

1. `bug_constfold_overflow_wrap` (#199, soundness): `-constfold` folds signed overflow, `INT_MIN / -1`, `INT_MIN % -1` and out-of-range shifts to wrapped constants, erasing Eva alarms (`cil.ml:3690-3693,3847-3893,2499`).
2. `bug_constfold_absorb_ub` (#200, soundness): absorbing rules `0 * e`, `0 << e`, `0 & e` drop operands with undefined behavior (`cil.ml:3854-3861,3881-3907`).
3. `bug_constfold_int_to_float_double_round` (#201, soundness): 64-bit integers cast to `float` through `double` (`cil.ml:3766-3773`).
4. `bug_hexfloat_single_double_round` (#202, soundness): hexadecimal `float` literals rounded twice (`typed_float.ml:424-437`, `cabs2cil.ml:5756-5760`).
5. `bug_const_subst_zero_fallback` (#203, soundness): non-constant and out-of-bounds indexed reads of `const` globals replaced by `0` (`substitute_const_globals.ml:15-22,66-95`).
6. `bug_const_subst_volatile` (#204, soundness): `const volatile` reads folded (`substitute_const_globals.ml:45-58`).
7. `bug_desig_brace_reinit_stale` (#205, soundness): a brace list after an element designator keeps the stale value (`cabs2cil.ml:8200-8222,8262-8278,2810-2928`).
8. `bug_union_multi_designator_rejected` (#206): valid union initializers with two designators rejected (`cabs2cil.ml:3084-3105`).
9. `bug_sizeof_vla_call_rejected` (#207): `sizeof` of a VLA type whose size contains a call rejected (`cabs2cil.ml:7062-7071`).
10. `bug_constexpr_lnot_logic_rejected` (#208): `!` as left operand of `&&` / `||` in an integer constant expression rejected (`cabs2cil.ml:7676-7691,7701-7709,5383-5388`); found by Part C.
11. `bug_packed_zero_width_bitfield_layout` (#209, soundness): `packed` bit-field layout differs from gcc and clang (`cil.ml:3244-3248,3352-3376`); found by Part C.
12. `bug_constfold_logical_unnormalized` (#210, soundness): `&&` / `||` folded to an operand instead of `0` / `1` under `-keep-logical-operators -constfold` (`cil.ml:2443-2466,3741-3749,3940-3949`).

## 4. Verification Gates

- [`../cil-verified/rocq/verify.sh`](../cil-verified/rocq/verify.sh): `source_hygiene`, `clean_build`, `assumption_audit`, `extraction_hygiene`, `ocaml_compile_and_smoke`, `negative_witnesses_and_report` (every `bug` witness must be `confirmed_live` in the differential report).
- [`../cil-verified/diff/run_diff.sh`](../cil-verified/diff/run_diff.sh): Parts A (C99 oracle), B (live reproducers, controls, evidence), C (seeded programs, three-way), D (direct OCaml probe of the kernel on `x86_64` and `x86_32`, structural signatures), E (extracted harness with mutants).
- [`../cil-verified/tests/test_cil_verified.py`](../cil-verified/tests/test_cil_verified.py): host checks of both reports, hygiene, shim and Dockerfile parity, witness catalogue, oracle regeneration, Markdown, and a Docker-gated offline replay (`FRAMAC_DOCKER_TESTS=1`).

All gates follow [`../AGENTS.md`](../AGENTS.md): offline containers without bind mounts, zero `Admitted`, zero custom axioms, byte-identical shims, LF line endings, explicit relative links, no emojis.

## 5. Shipped Results and Plan Deviations

- Rocq (`6/6` gates): 9 files, 3,544 lines, 165 proved statements (113 Theorems + 52 Lemmas), 0 `Admitted`; assumption classes 86 closed, 24 Stdlib.Reals only, 3 Stdlib.Reals + CompCert `Events` (bridge only), 0 unexpected. 47 extracted operations (36 verified + 11 `_upstream`). Metrics in [`../cil-verified/rocq/rocq_report.json`](../cil-verified/rocq/rocq_report.json).
- Differential (`5/5` parts): Part A 666 oracle records; Part B 12/12 reproducers, 12/12 controls, 5/5 evidence runs; Part C 48 programs and 1,713 observations, ground truth and model agree on 48/48, live agrees on 45 and the other 3 are attributed to #208 and #209; Part D 12,754/12,754 upstream-model agreements over 14 families, 0 unexplained verified differences, 33/33 structural signatures; Part E 31,791 checks over 47/47 operations, 7/7 mutants caught. Metrics in [`../cil-verified/diff/diff_report.json`](../cil-verified/diff/diff_report.json).
- Deviation, upstream version: all defects were observed on Frama-C `35.0~~dev (Bromine)` (git `438c6df4c2`) from `framac-dropin-src:local` only.
- Deviation, upstream API: Frama-C 35 has `Cil.bytesAlignOf` instead of `alignOf_int`, and needs `-keep-unused-types` for the Part D probe to see unused struct types.
- Deviation, CompCert coverage: `Cop` wraps signed overflow, so the bridge proves agreement only where C99 defines the result; CompCert has no `packed` or wide bit-fields, so those layouts rest on measured gcc and clang facts (Parts A, C, D) rather than on `Ctypes`.
- Deviation, extraction: Flocq's `BSN2B'` is replaced by a total equivalent at extraction to avoid `assert false` (see [`../cil-verified/TCB_AUDIT.md`](../cil-verified/TCB_AUDIT.md)).
- Deviation, sanitizers: clang's ASan/UBSan runtimes are missing in the image; Part A and Part C use gcc for the sanitizer builds.
- Scope of the folding defects: #199, #200, #203, #204 need `-constfold`; #210 needs `-keep-logical-operators -constfold`. The `_Bool` cast truncation of `Cil.constFold` (`(int)(_Bool)256` folds to `0`) is tracked as API-level issue #211 (`bug`, `soundness`, `upstream-pending`); it has no `WITNESS` entry because no C program reaches it (the front end normalizes `_Bool` casts).
- Deviation, Part C criterion: the eacsl convention excludes every defect shape from the seeded programs so that any live mismatch is a new finding. Here the shapes of #208 and #209 were found by Part C and are attributed instead: a program passes when gcc, clang, UBSan, the Python truth and the extracted model agree, and a live-only mismatch matches a confirmed defect (`attribute_seeded_mismatch`). Live Frama-C agrees on 45/48 programs; the other 3 are attributed (2 to #209, 1 to #208), and the layout attribution is cross-checked by Part D (65/65 seeded layouts agree with the upstream layout model on both machdeps).
- Upstream reporting: no upstream report has been filed or drafted; packaging (likely one `Cil.constFold` package for #199, #200, #201, #210, #211, one `substitute_const_globals` package for #203, #204, and one `cabs2cil` initializer / constant-expression package for #205 to #208) is left to the owner.
