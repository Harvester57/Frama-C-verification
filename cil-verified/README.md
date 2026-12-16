# `Cil_core`: Formally Verified Model of the Frama-C CIL Front End

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** Integer kinds with sizes read from a machine description record, integer conversions and promotions on arithmetic types, layout of a list of field descriptors, evaluation and folding of integer-kinded expressions, and elaboration of designated initializers into value trees. A small read-expression language models substitution of constant globals.
>
> **Central types:** `atype` (inductive type, `3` constructors, [`CilTypes.v`](./rocq/CilTypes.v)); `expr` (inductive type, `6` constructors, [`CilConstFold.v`](./rocq/CilConstFold.v)); `fdesc` (record, `4` fields, [`CilLayout.v`](./rocq/CilLayout.v)); `init` (inductive type, `2` constructors, [`CilInit.v`](./rocq/CilInit.v)).
>
> **Limits of the model:**
>
> - Folded expressions are integer-kinded (constants, variables, unary and binary operators, casts, conditionals); statements, functions, declarations and pointer values have no type in the model. (`expr` in [`CilConstFold.v`](./rocq/CilConstFold.v))
> - Arithmetic types are an integer kind, a bit-field of an integer kind, or float or double; pointer, array, struct and function types are not constructors. (`atype` in [`CilTypes.v`](./rocq/CilTypes.v))
> - Layout takes field descriptors with a size, an alignment, an optional bit-field width and an alignment request; the type of a field is not represented. (`fdesc` in [`CilLayout.v`](./rocq/CilLayout.v))
> - Initialized objects are trees of scalars, arrays, structs and unions whose scalar values are integers. (`otype` in [`CilInit.v`](./rocq/CilInit.v))
>
> **Operations:** `36` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `11` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `1` class A1, `6` class B, `29` class C (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `1` of the operations that analyses call received the same arguments in every counted call. Analyses also call `8` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-14`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Stage 34 of the verification campaign. `Cil_core` formalizes the core of the Frama-C CIL front end (C99 typing, layout and bit-fields, constant folding, initializer elaboration, `const` global substitution) in Rocq 9.2 against upstream CompCert 3.18 and Flocq 4.2.2, extracts it to OCaml 5.5.2, and checks it differentially against live Frama-C, gcc and clang.

Upstream under test: Frama-C `35.0~~dev (Bromine)`, source tree `VERSION 35~dev`, git `438c6df4c2`, from the local image `framac-dropin-src:local` (see [`../docs/PLAN_CIL_VERIFIED.md`](../docs/PLAN_CIL_VERIFIED.md)).

Modeled subsystems (upstream paths under `src/kernel/`):

1. Types and conversions: `services/ast_queries/ast_types.ml`, `internals/runtime/machdep.ml`, `services/ast_queries/cil.ml` (integer kinds and ranks, `integralPromotion`, `arithmeticConversion`, literal typing, `need_cast`, conversions to `_Bool`), on the `x86_64` and `x86_32` machdeps.
2. Layout: `cil.ml` `bitsSizeOf`, `bitsOffset`, `bytesAlignOf` (struct, union, array, bit-field, zero-width bit-field, `packed`, `aligned`).
3. Constant folding: `cil.ml` `constFold`, `constFoldBinOp` (integer and floating-point cases), `internals/typing/cabs2cil.ml` condition expressions, and `src/lib/floating_point/typed_float.ml` (literals).
4. Initializers and substitution: `cabs2cil.ml` designated initializers (`setOneInit`, `doInit`, `collectInitializer`), `sizeof` of VLA types, and `internals/typing/substitute_const_globals.ml` (`-constfold`).

## Verification Summary

| Item | Result |
| --- | --- |
| Rocq gates ([`./rocq/verify.sh`](./rocq/verify.sh)) | 6/6 passed, offline, [`./rocq/rocq_report.json`](./rocq/rocq_report.json) |
| Proved statements | 230 (121 Theorems + 109 Lemmas), 0 `Admitted` |
| Assumption audit (every Theorem) | 86 closed, 32 Stdlib.Reals only, 3 Stdlib.Reals + CompCert `Events` parameters (all in the bridge), 0 unexpected axioms |
| Rocq sources | 9 files, 4,644 lines (largest: [`./rocq/CilCompCertBridge.v`](./rocq/CilCompCertBridge.v), 1,164) |
| Extracted OCaml | [`./rocq/extracted/cil_core_rocq.ml`](./rocq/extracted/cil_core_rocq.ml) (4,177 lines) and `.mli` (1,225 lines); 47 `api_*` operations (36 verified + 11 `_upstream`) |
| Differential campaign ([`./diff/run_diff.sh`](./diff/run_diff.sh)) | 5/5 parts passed, offline, [`./diff/diff_report.json`](./diff/diff_report.json) |
| Live defects | 12 confirmed, issues #199 to #210; 1 API-level defect, issue #211 |

Differential parts:

- Part A: C99 oracle [`./diff/c99_cil_oracle.c`](./diff/c99_cil_oracle.c) (generated by [`./diff/gen_c99_oracle.py`](./diff/gen_c99_oracle.py)), 666 records (12 sizes, 12 alignments, 24 promotions, 288 usual arithmetic conversions, 204 conversions, 40 literal types, 22 bit-field promotions, 48 layouts, 16 defect-shape truths), byte-identical under gcc and clang at `-O0` and `-O2`, clean under gcc ASan+UBSan (clang's sanitizer runtimes are not installed in the image).
- Part B: 12 live defect reproducers, 12 controls and 5 evidence programs in [`./diff/live/`](./diff/live/), run through `frama-c -eva` with and without `-constfold`; 12/12 reproduce the defect, 12/12 controls agree with gcc and clang, 5/5 evidence runs (UBSan) confirm the ground truth.
- Part C: 48 seeded UB-free programs ([`./diff/seeded_programs.py`](./diff/seeded_programs.py): typed constant, enumerator and variable expressions, random struct layouts with bit-fields, designated initializers), 1,713 observations. gcc and clang (`-O0`, `-O2`), UBSan, the exact Python truth and the extracted model agree on all 48; live Frama-C agrees on 45, and the 3 others are explained by confirmed defects (2 by #209, 1 by #208, both found by this part).
- Part D: a module loaded into live Frama-C on `x86_64` and `x86_32` compares `integralPromotion`, `arithmeticConversion`, `need_cast`, `bitsSizeOf` / `bytesAlignOf`, `constFold` (4,000 random expressions), integer-to-`float` folding (2,000) and the AST layouts of the Part C structs with the extracted models: 12,754/12,754 agree with the `_upstream` models; the verified models agree on 11,689 and every one of the 1,065 differences is attributed to a documented rule (a confirmed defect or a cast that the verified `need_cast` keeps); 33/33 structural signatures of the defects found in the Frama-C sources.
- Part E: [`./diff/diff_probe_extracted.ml`](./diff/diff_probe_extracted.ml) runs 31,791 checks over all 47 operations (666/666 oracle records, 1,713 Part C predictions, the verified and upstream models on every Part B reproducer and control, randomized folding / substitution / condition / layout / float sweeps); 7/7 intentional mutants caught.

## File Index

| File | Content |
| --- | --- |
| [`./rocq/CilTypes.v`](./rocq/CilTypes.v) | Machdeps, integer kinds, conversions (`conv_ik_in_range`), promotions (`integer_promotion_preserves_values_*`, `bitfield_promotion_preserves_values`), usual arithmetic conversions, literal types, `cast_elision_sound`, `need_cast_upstream_sound` |
| [`./rocq/CilConstFold.v`](./rocq/CilConstFold.v) | Strict C99 evaluation with undefined behavior as `None`, verified folder (`const_fold_sound`, `const_fold_preserves_ub`), condition expressions, faithful upstream folder |
| [`./rocq/CilFloatFold.v`](./rocq/CilFloatFold.v) | Integer-to-`float` folding, hexadecimal `float` literals, `_Bool` conversion of doubles, against CompCert `Floats` |
| [`./rocq/CilLayout.v`](./rocq/CilLayout.v) | Struct / union / array layout with bit-fields (`layout_no_overlap`, `layout_aligned`, `struct_size_covers`), gcc facts on both machdeps, upstream layout model |
| [`./rocq/CilInit.v`](./rocq/CilInit.v) | Designated initializer elaboration, union initializers, `const` substitution (`subst_sound`), VLA `sizeof` |
| [`./rocq/CilApi.v`](./rocq/CilApi.v) | 47 flat extractable operations |
| [`./rocq/CilCompCertBridge.v`](./rocq/CilCompCertBridge.v) | Bridges to CompCert `Integers`, `Floats`, `Values`, `Ctypes`, `Cop`, `Clight`, `ClightBigstep` |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | `WITNESS` catalogue, `refute_buggy_*` / `fixed_*_satisfies_spec` pairs and `companion_*` theorems |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for all 121 Theorems, extraction |
| [`./diff/diff_driver.py`](./diff/diff_driver.py), [`./diff/diff_probe_upstream.ml`](./diff/diff_probe_upstream.ml) | Differential driver, Part D probe |
| [`./tests/test_cil_verified.py`](./tests/test_cil_verified.py) | Host QA suite |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base and modeling caveats |

## Confirmed Live Defects (Frama-C `35.0~~dev`)

Every defect has a live reproducer and control (Part B), a structural signature (Part D), a model-agreement check (Part E), and a `refute_buggy_<stem>` / `fixed_<stem>_satisfies_spec` / `companion_<stem>_*` triple in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v). Labels: `bug`, `upstream-pending`, plus `soundness` where marked. Line numbers refer to git `438c6df4c2`.

| Issue | Defect ID | Class | Upstream location | Live symptom |
| --- | --- | --- | --- | --- |
| [#199](https://github.com/Harvester57/Frama-C-verification/issues/199) | `bug_constfold_overflow_wrap` | Soundness | `cil.ml:3690-3693,3847-3893` | `-constfold` folds `INT_MAX + 1`, `INT_MIN / -1`, `INT_MIN % -1`, `1 << 31` to wrapped constants: 6 Eva alarms become 0 |
| [#200](https://github.com/Harvester57/Frama-C-verification/issues/200) | `bug_constfold_absorb_ub` | Soundness | `cil.ml:3854-3861,3881-3907` | `0 * e`, `0 << e`, `0 & e` drop an operand with undefined behavior: 3 alarms become 0 |
| [#201](https://github.com/Harvester57/Frama-C-verification/issues/201) | `bug_constfold_int_to_float_double_round` | Soundness | `cil.ml:3766-3773` | `(float)(2^54 + 2^30 + 1)` folded through `double` (double rounding), in every mode |
| [#202](https://github.com/Harvester57/Frama-C-verification/issues/202) | `bug_hexfloat_single_double_round` | Soundness | `typed_float.ml:424-437`, `cabs2cil.ml:5756-5760` | `0x1.0000010000000000000001p0f` is rounded to `double` then to `float`: `1.0` instead of `1.0000001` |
| [#203](https://github.com/Harvester57/Frama-C-verification/issues/203) | `bug_const_subst_zero_fallback` | Soundness | `substitute_const_globals.ml:15-22,66-95` | `-constfold` replaces `t[i]` (non-constant `i`) and out-of-bounds reads of `const` arrays by `0` |
| [#204](https://github.com/Harvester57/Frama-C-verification/issues/204) | `bug_const_subst_volatile` | Soundness | `substitute_const_globals.ml:45-58` | `-constfold` folds reads of `const volatile` globals to their initializer |
| [#205](https://github.com/Harvester57/Frama-C-verification/issues/205) | `bug_desig_brace_reinit_stale` | Soundness | `cabs2cil.ml:8200-8222,8262-8278,2810-2928` | `{ .b[1] = 5, .b = { 7 } }` keeps `b[1] == 5` (gcc and clang: `0`) |
| [#206](https://github.com/Harvester57/Frama-C-verification/issues/206) | `bug_union_multi_designator_rejected` | Valid C99 rejected | `cabs2cil.ml:3084-3105` | "Can initialize only one field for union" |
| [#207](https://github.com/Harvester57/Frama-C-verification/issues/207) | `bug_sizeof_vla_call_rejected` | Valid C99 rejected | `cabs2cil.ml:7062-7071` | `sizeof(int[f()])` aborts with "Call to f in constant." |
| [#208](https://github.com/Harvester57/Frama-C-verification/issues/208) | `bug_constexpr_lnot_logic_rejected` | Valid C99 rejected | `cabs2cil.ml:7676-7691,7701-7709,5383-5388` | `enum { E = !1 || 0 };` aborts with "Constant expression tmp has effects" |
| [#209](https://github.com/Harvester57/Frama-C-verification/issues/209) | `bug_packed_zero_width_bitfield_layout` | Soundness | `cil.ml:3244-3248,3352-3376` | `packed` structs with zero-width or byte-spanning bit-fields: sizes and offsets differ from gcc and clang |
| [#210](https://github.com/Harvester57/Frama-C-verification/issues/210) | `bug_constfold_logical_unnormalized` | Soundness | `cil.ml:2443-2466,3741-3749,3940-3949` | `-keep-logical-operators -constfold`: `((y * 0 + 5) && 7) & 3` evaluates to `3`, not `1` |

API-level defect ([#211](https://github.com/Harvester57/Frama-C-verification/issues/211), labels `bug`, `soundness`, `upstream-pending`): `Cil.constFold` folds a cast of an integer constant to `_Bool` by 8-bit truncation (`(int)(_Bool)256` folds to `0`; C99 gives `1`), at `cil.ml:3737-3750` and `2443-2466`. The C front end normalizes `_Bool` casts before folding and, without `-keep-logical-operators`, expands `&&` / `||` into control flow, so no C program reaches it or the operand-returning `&&` / `||` of #210 in default mode. It has no `WITNESS` entry (gate 6 requires a live C reproducer); the specification is `CilTypes.bool_conv_int_spec`, and the upstream rule is `CilConstFold.kint_up`. In Part E, the verified and upstream folders give different values on 35 seeded constant expressions; every one of them contains a `_Bool` cast or `&&` / `||`, and live Frama-C agrees with gcc on all of them.

## Reproducing Offline

```powershell
.\tools\rocq_dev.ps1 init cil -Image cil-rocq:local
```

The 6-gate verification runs `cd cil-verified/rocq && ./verify.sh` inside `cil-rocq:local` (built from [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)) with `fval-verified/rocq` staged next to it for shim parity; the differential campaign runs `cd cil-verified/diff && ./run_diff.sh` inside `framac-dropin-src:local`. Both use `docker create --network=none`, `docker cp`, `docker start -a`, `docker cp`, `docker rm -f` (no bind mounts), as automated by the Docker-gated test:

```powershell
$env:FRAMAC_DOCKER_TESTS = "1"; pytest cil-verified/tests -n 0
```
