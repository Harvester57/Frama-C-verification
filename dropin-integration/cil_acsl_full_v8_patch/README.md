# Drop-In v8b: Full CIL, CilTransform, and ACSL Typing Kernel Wiring

Drop-In v8b (`cil_acsl_full_v8_patch`) layers three pairwise file-disjoint
`src/kernel/` sub-patches additively on top of the 46-core verified Frama-C stack
(reusing `Cil_core_rocq`, `Cil_transform_core_rocq`, and `Acsl_typing_core_rocq`
compiled and exported via `frama-c.verified_non_eva_cores`). It wires all 17
remaining unwired live defects across CIL (`#203`-`#209`), CIL transformations
(`#246`-`#253`), and ACSL typing (`#241`-`#242`) with **17/17** defects fixed,
**17/17** paired controls passing, **0** crashes, **5/5** 4-way `gcc`/`clang` C99
oracle parity checks, **2/2** `-ulevel -print -ocode` compile-and-run parity
checks, **19/19** existing `non_eva_patch` CIL/ACSL non-regression checks across
all 15 prior issues, and **0** unexpected regressions across **1655** upstream
`ptests`.

## 1. Files and Layout

| File | Purpose |
| --- | --- |
| [apply_cil_acsl_full_v8_patch.sh](./apply_cil_acsl_full_v8_patch.sh) | Applies the 3 disjoint `src/kernel/` sub-patches (supports `--only <subpatch>`) |
| [run_cil_acsl_full_v8_dropin.sh](./run_cil_acsl_full_v8_dropin.sh) | Offline end-to-end runner inside `framac-dropin-src:local` (`--network=none`) |
| [cil_acsl_full_v8_report.py](./cil_acsl_full_v8_report.py) | Composition audit, 17-case replay, 4-way C99 oracle parity, non-regression, and ptests diff classifier |
| [patches/cil_core_full.patch](./patches/cil_core_full.patch) | `Cil_core_rocq` wiring (`#203`-`#209`) in `substitute_const_globals.ml`, `cabs2cil.ml`, `cil.ml` |
| [patches/cil_transform_full.patch](./patches/cil_transform_full.patch) | `Cil_transform_core_rocq` wiring (`#246`-`#253`) in `unfold_loops.ml`, `inline.ml`, `contract_special_float.ml` |
| [patches/acsl_typing_full.patch](./patches/acsl_typing_full.patch) | `Acsl_typing_core_rocq` wiring (`#241`-`#242`) in `logic_typing.ml` |
| [ptests_classification.json](./ptests_classification.json) | Complete classification of all 52 differing upstream `ptests` (45 soundness fixes, 7 precision diffs) |
| [cil_acsl_full_v8_dropin_report.json](./cil_acsl_full_v8_dropin_report.json) | Machine-readable verification report (`passed: true`, 53.0s build + install) |
| [TCB_AUDIT.md](./TCB_AUDIT.md) | Extracted core provenance, hygiene audit, and live-data call-site traceability matrix |
| [test_cil_acsl_full_v8_patch.py](../tests/test_cil_acsl_full_v8_patch.py) | Host pytest suite validating composition, live Rocq routing, report completeness, and hygiene |

## 2. Targeted Live Defects (17/17 Fixed, 17/17 Controls Passed)

### `Cil_core_rocq` (`patches/cil_core_full.patch`, 7/7)

| Issue | Upstream File | Summary | Verified Hook | Reproducer / Control |
| --- | --- | --- | --- | --- |
| `#203` | `src/kernel/internals/typing/substitute_const_globals.ml` | Do not replace non-constant or OOB `const` global array reads by `0` under `-constfold` | `Cil_core_rocq.subst` | [203](./reproducers/cil_core/203_const_subst_zero_fallback.c) / [ctl](./reproducers/cil_core/203_const_subst_zero_fallback_ctl.c) |
| `#204` | `src/kernel/internals/typing/substitute_const_globals.ml` | Do not fold reads of `const volatile` globals under `-constfold` | `Cil_core_rocq.subst` | [204](./reproducers/cil_core/204_const_subst_volatile.c) / [ctl](./reproducers/cil_core/204_const_subst_volatile_ctl.c) |
| `#205` | `src/kernel/internals/typing/cabs2cil.ml` | Reset subobject on designated brace re-initialization `{ .b[1] = 5, .b = { 7 } }` | `Cil_core_rocq.elab` | [205](./reproducers/cil_core/205_desig_brace_reinit_stale.c) / [ctl](./reproducers/cil_core/205_desig_brace_reinit_stale_ctl.c) |
| `#206` | `src/kernel/internals/typing/cabs2cil.ml` | Accept valid C99 union initializers with multiple designators (last wins) | `Cil_core_rocq.initialize` | [206](./reproducers/cil_core/206_union_multi_designator.c) / [ctl](./reproducers/cil_core/206_union_multi_designator_ctl.c) |
| `#207` | `src/kernel/internals/typing/cabs2cil.ml` | Accept and evaluate C99 `sizeof(int[f()])` VLA size calls once | `Cil_core_rocq.sizeof_array` | [207](./reproducers/cil_core/207_sizeof_vla_call.c) / [ctl](./reproducers/cil_core/207_sizeof_vla_call_ctl.c) |
| `#208` | `src/kernel/internals/typing/cabs2cil.ml` | Fold logical negation on left of `&&` / `||` in integer constant expressions (`enum { E = !1 || 0 };`) | `Cil_core_rocq.cond_const` | [208](./reproducers/cil_core/208_constexpr_lnot_logic.c) / [ctl](./reproducers/cil_core/208_constexpr_lnot_logic_ctl.c) |
| `#209` | `src/kernel/services/ast_queries/cil.ml` | Match `gcc`/`clang` layout for packed struct zero-width and byte-spanning bit-fields | `Cil_core_rocq.place` | [209](./reproducers/cil_core/209_packed_bitfield_layout.c) / [ctl](./reproducers/cil_core/209_packed_bitfield_layout_ctl.c) |

### `Cil_transform_core_rocq` (`patches/cil_transform_full.patch`, 8/8)

| Issue | Upstream File | Summary | Verified Hook | Reproducer / Control |
| --- | --- | --- | --- | --- |
| `#246` | `src/kernel/internals/typing/unfold_loops.ml` | Rebind `\at(e, LoopEntry)` inside the residual loop to the pre-unroll entry label | `Cil_transform_core_rocq.rebind_ulab`, `unroll_annot_fixed` | [246](./reproducers/cil_transform/246_ulevel_residual_loopentry.c) / [ctl](./reproducers/cil_transform/246_ulevel_residual_loopentry_ctl.c) |
| `#247` | `src/kernel/services/ast_transformations/inline.ml` | Rebind callee `\at(e, Pre)` to a fresh call-site pre-state label after formal init | `Cil_transform_core_rocq.rebind` | [247](./reproducers/cil_transform/247_inline_pre_label.c) / [ctl](./reproducers/cil_transform/247_inline_pre_label_ctl.c) |
| `#248` | `src/kernel/services/ast_transformations/contract_special_float.ml` | Negate only `assumes` (not `requires`) of removed special-float behaviors | `Cil_transform_core_rocq.sf_fixed` | [248](./reproducers/cil_transform/248_special_float_negated_requires.c) / [ctl](./reproducers/cil_transform/248_special_float_negated_requires_ctl.c) |
| `#249` | `src/kernel/services/ast_transformations/contract_special_float.ml` | Intersect default and remaining behavior `assigns`/`allocates` on merge | `Cil_transform_core_rocq.sf_fixed`, `intersect_assigns` | [249](./reproducers/cil_transform/249_special_float_merge_assigns.c) / [ctl](./reproducers/cil_transform/249_special_float_merge_assigns_ctl.c) |
| `#250` | `src/kernel/internals/typing/unfold_loops.ml` | Check loop invariants as assertions on every unrolled copy, not only residual loop | `Cil_transform_core_rocq.unroll_annot_fixed` | [250](./reproducers/cil_transform/250_ulevel_invariant_residual_only.c) / [ctl](./reproducers/cil_transform/250_ulevel_invariant_residual_only_ctl.c) |
| `#251` | `src/kernel/internals/typing/unfold_loops.ml` | Allocate fresh copied local names avoiding collisions with existing variables | `Cil_transform_core_rocq.copy_name_fixed` | [251](./reproducers/cil_transform/251_ulevel_copy_name_capture.c) / [ctl](./reproducers/cil_transform/251_ulevel_copy_name_capture_ctl.c) |
| `#252` | `src/kernel/internals/typing/unfold_loops.ml` | Retarget copied `goto` statements aimed at a labelled loop to the outer unrolled block | `Cil_transform_core_rocq.retarget_fixed` | [252](./reproducers/cil_transform/252_ulevel_goto_loop_label.c) / [ctl](./reproducers/cil_transform/252_ulevel_goto_loop_label_ctl.c) |
| `#253` | `src/kernel/services/ast_transformations/inline.ml` | Emit callee `requires` as checked assertions at the head of the inlined block | `Cil_transform_core_rocq.inline_req_annot_fixed` | [253](./reproducers/cil_transform/253_inline_requires_dropped.c) / [ctl](./reproducers/cil_transform/253_inline_requires_dropped_ctl.c) |

### `Acsl_typing_core_rocq` (`patches/acsl_typing_full.patch`, 2/2)

| Issue | Upstream File | Summary | Verified Hook | Reproducer / Control |
| --- | --- | --- | --- | --- |
| `#241` | `src/kernel/services/ast_queries/logic_typing.ml` | Enforce strict positivity across `if` conditions (pred/term), `^^` xor, and conclusion-level `if` | `Acsl_typing_core_rocq.check_hyp`, `check_concl` | [241](./reproducers/acsl_typing/241_inductive_positivity_ite_xor.c) / [ctl](./reproducers/acsl_typing/241_inductive_positivity_ite_xor_ctl.c) |
| `#242` | `src/kernel/services/ast_queries/logic_typing.ml` | Reject `p - q` on incompatible pointee types instead of silently casting | `Acsl_typing_core_rocq.type_ptr_sub` | [242](./reproducers/acsl_typing/242_ptr_minus_incompatible.c) / [ctl](./reproducers/acsl_typing/242_ptr_minus_incompatible_ctl.c) |

## 3. C99 Oracle Parity and Non-Regression

- **4-way C99 oracle parity (`#205`-`#209`)**: `5/5` exact agreement across
  `gcc -std=c99`, `clang -std=c99`, `frama-c -eva`, and `frama-c -constfold -eva`.
- **`-ulevel 3 -print -ocode` compile-and-run (`#251`-`#252`)**: `2/2` compile
  cleanly under both `gcc` and `clang` (`-std=c99 -Wall -Werror -Wno-unused-label`)
  with zero `__invalid_label` diagnostics and exact stdout match against original
  `gcc`/`clang` (`6303` on `#251`, `5 7` on `#252`).
- **Existing `non_eva_patch` CIL/ACSL non-regression**: `19/19` cases across all
  `15` previously wired issues (`#199`-`#202`, `#210`-`#211`, `#236`-`#240`,
  `#243`-`#245`, `#298`) pass `100%` with `0` regressions.

## 4. Upstream `ptests` Results (1655 Total, 0 Unexpected Regressions)

| Suite | Total | Identical | Soundness Fixes | Precision Diffs | Unexpected |
| --- | ---: | ---: | ---: | ---: | ---: |
| `tests/syntax` | 563 | 560 | 1 | 2 | 0 |
| `tests/spec` | 230 | 219 | 10 | 1 | 0 |
| `tests/cil` | 31 | 31 | 0 | 0 | 0 |
| `tests/misc` | 164 | 162 | 1 | 1 | 0 |
| `tests/pretty_printing` | 8 | 6 | 2 | 0 | 0 |
| `plugins/eva/tests/value` | 554 | 522 | 31 | 1 | 0 |
| `plugins/wp/tests/wp_acsl` | 105 | 103 | 0 | 2 | 0 |
| **Total** | **1655** | **1603** | **45** | **7** | **0** |

Two diffs are directly introduced by Drop-In v8b (the remaining 50 are inherited
from earlier layers of the 46-core stack):
- `tests/spec/loop_labels_unroll.0` (`soundness_fix`): `#246`/`#250` rebind
  `\at(x, LoopEntry)` in the residual loop and emit loop-invariant assertions on
  each unrolled iteration.
- `tests/syntax/built.0` (`precision`): `#208` folds `!(!0)` to `0` in a constant
  array size expression.

## 5. Offline Reproduction

Run inside an ephemeral offline `framac-dropin-src:local` container using
`docker create --network=none` + `docker cp` (never `-v` bind mounts on OneDrive):

```bash
bash dropin-integration/cil_acsl_full_v8_patch/run_cil_acsl_full_v8_dropin.sh /tmp/work /tmp/v8_out
```
