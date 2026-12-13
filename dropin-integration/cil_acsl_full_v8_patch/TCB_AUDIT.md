# Drop-In v8b TCB Audit (`cil_acsl_full_v8_patch`)

This document audits the trusted computing base (TCB), extracted core provenance,
patch composition boundaries, and live-data Rocq call-site traceability for
Drop-In v8b (`Cil_core_rocq`, `Cil_transform_core_rocq`, `Acsl_typing_core_rocq`)
layered additively on top of the 46-core verified Frama-C stack.

## 1. Extracted Core Provenance and Hygiene

Drop-In v8b introduces zero new extracted OCaml files and zero vendored copies.
It reuses the three Rocq-extracted cores already compiled and exported into
`frama-c.verified_non_eva_cores` (re-exported via `frama-c.fclib` by
[apply_non_eva_patch.sh](../non_eva_patch/apply_non_eva_patch.sh)) directly from
their read-only sibling stage directories:

| Extracted Core | Source `.ml` / `.mli` | Lines (`.ml` / `.mli`) | SHA-256 Prefix (`.ml` / `.mli`) | `Obj.magic` | `assert false` | `==` | Mutable `ref` / `:=` |
| --- | --- | ---: | --- | ---: | ---: | ---: | ---: |
| `Cil_core_rocq` | [cil_core_rocq.ml](../../cil-verified/rocq/extracted/cil_core_rocq.ml) / [cil_core_rocq.mli](../../cil-verified/rocq/extracted/cil_core_rocq.mli) | 4080 / 1218 | `5900aadf46fd3dc0` / `f1601aadb003f2b1` | 0 | 0 | 0 | 0 |
| `Cil_transform_core_rocq` | [cil_transform_core_rocq.ml](../../cil-transform-verified/rocq/extracted/cil_transform_core_rocq.ml) / [cil_transform_core_rocq.mli](../../cil-transform-verified/rocq/extracted/cil_transform_core_rocq.mli) | 2067 / 630 | `6865975e331f2a03` / `4c6e60b32bb90360` | 0 | 0 | 0 | 0 |
| `Acsl_typing_core_rocq` | [acsl_typing_core_rocq.ml](../../acsl-typing-verified/rocq/extracted/acsl_typing_core_rocq.ml) / [acsl_typing_core_rocq.mli](../../acsl-typing-verified/rocq/extracted/acsl_typing_core_rocq.mli) | 2631 / 732 | `1335c0b3aaa14ec6` / `c7a770ee0e291e9f` | 0 | 0 | 0 | 0 |

Shared arithmetic shim: [zarith_shim.ml](../../fval-verified/rocq/zarith_shim.ml) (121 lines, SHA-256 prefix `63301c0e6b33dad6`).

## 2. Patch Surface and Disjointness Boundaries

All three sub-patches in `./patches/` are strictly confined to `src/kernel/`, touch
zero `dune` files, are pairwise file-disjoint, and overlap with earlier drop-in
layers only on the three explicitly additive `non_eva_patch` files (`cabs2cil.ml`,
`cil.ml`, `logic_typing.ml`) at non-overlapping hunks:

| Sub-Patch | Touched Upstream Files (`src/kernel/` only) | Prior Layer Overlap |
| --- | --- | --- |
| [cil_core_full.patch](./patches/cil_core_full.patch) | `src/kernel/internals/typing/substitute_const_globals.ml`, `src/kernel/internals/typing/cabs2cil.ml`, `src/kernel/services/ast_queries/cil.ml` | Additive over `non_eva_patch` on `cabs2cil.ml` and `cil.ml` only |
| [cil_transform_full.patch](./patches/cil_transform_full.patch) | `src/kernel/internals/typing/unfold_loops.ml`, `src/kernel/services/ast_transformations/inline.ml`, `src/kernel/services/ast_transformations/contract_special_float.ml` | None (0 prior layers) |
| [acsl_typing_full.patch](./patches/acsl_typing_full.patch) | `src/kernel/services/ast_queries/logic_typing.ml` | Additive over `non_eva_patch` on `logic_typing.ml` only |

## 3. Live-Data Call-Site Traceability Matrix

Every defect fix routes live Frama-C AST/CIL/ACSL data directly through a verified
Rocq function and consumes the returned value to drive control flow or AST output:

<!-- BEGIN GENERATED: hooks-1 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Verified Rocq Function | Live Inputs & Decision Consumed |
| --- | --- | --- | --- |
| `#203` | `substitute_const_globals.ml`: `can_substitute_global_read` / `vexpr` | `Cil_core_rocq.subst` | Live `is_const`, `is_volatile`, array dimension bound, and folded index (`RConst iv` or `RVar 0`); substitutes only on `RConst _` result |
| `#204` | `substitute_const_globals.ml`: `vglob` / `can_substitute_global_read` | `Cil_core_rocq.subst` | Live deep `is_volatile_deep` flag in `cglobal`; blocks registration and folding of `const volatile` globals |
| `#205` | `cabs2cil.ml`: `doInit` (`TArray` and `TComp` `COMPOUND_INIT`) | `Cil_core_rocq.elab`, `Cil_core_rocq.get_at` | Live existing `preInit` subobject at `so'.curOff` (`OArr`/`OStruct`/`OUnion`); clears stale subobject to `NoInitPre` when `elab true false` resets populated slot to `0` |
| `#206` | `cabs2cil.ml`: `setOneInit` (`Field` on union `CompoundPre`) | `Cil_core_rocq.initialize` | Live union field count `OUnion`, prior active field index `prev_idx`, and new designator `idx`; clears prior member and updates `pMaxIdx` to `active` |
| `#207` | `cabs2cil.ml`: `doExp` (`Cabs.TYPE_SIZEOF`) | `Cil_core_rocq.sizeof_array` | Live element byte size, VLA effect flag, and dimension expression; preserves side-effect chunk `se` when `eval_cnt > 0` and uses `prod_bytes` or `SizeOf * dim` |
| `#208` | `cabs2cil.ml`: `doCondExp` (`UNARY NOT`, `simplify_binop`) | `Cil_core_rocq.cond_const` | Live integer constant operands (`CNot`, `CAnd`, `COr` over `CLit z`) when `asconst <> CNoConst`; emits folded `IInt` constant directly |
| `#209` | `cil.ml`: `offsetOfFieldAcc_GCC` | `Cil_core_rocq.place` | Live `packed` flag, `sofar.oaFirstFree`, and `fdesc` (`fd_size`, `fd_align`, `fd_bits`); uses returned `(start, width)` for all GCC struct fields and bit-fields |
| `#241` | `logic_typing.ml`: `check_horn_clause_{term,pred,main}`, `find_occurrences_{term,pred}` | `Acsl_typing_core_rocq.check_hyp`, `Acsl_typing_core_rocq.check_concl` | Live translated `hyp`/`concl` from inductive case AST (`HIf`, `HXor`, `CIf`) and polarity; enforces `` `Both `` polarity and rejects non-positive cases |
| `#242` | `logic_typing.ml`: `term` (`Bsub` pointer-pointer) | `Acsl_typing_core_rocq.type_ptr_sub` | Live unrolled pointee C types (`ctype_to_at`) of `t1` and `t2`; raises `ctxt.error` when `type_ptr_sub` returns `None` |
| `#246` | `unfold_loops.ml`: `update_loop_entry` / `vstmt_aux` (`Loop`) | `Cil_transform_core_rocq.rebind_ulab`, `Cil_transform_core_rocq.unroll_annot_fixed` | Live `loop_entry.sid`, `number`, and `vlogic_label`; descends into residual loop (`~residual_loop:sloop`) while still skipping nested inner loops |
| `#247` | `inline.ml`: `inline_call` (`vlogic_label`) | `Cil_transform_core_rocq.rebind` | Live `pre_stmt.sid` and `logic_label` (`APre`); rebinds callee `Pre` to call-site `pre_stmt` placed immediately after formal `inits` |
| `#248` | `contract_special_float.ml`: `update_spec` / `negate_behavior_preconds` | `Cil_transform_core_rocq.sf_fixed`, `Cil_transform_core_rocq.holds_all` | Live `ctr`/`bhv` built from spec behaviors; confirms removed-behavior negation uses `bhv.b_assumes` only (not `bhv.b_requires`) |
| `#249` | `contract_special_float.ml`: `update_spec` / `intersect_from_lists` / `intersect_alloc_lists` | `Cil_transform_core_rocq.sf_fixed`, `Cil_transform_core_rocq.intersect_assigns` | Live interned `assigns`/`allocation` term ID lists; intersects frames when exact (`Writes []` preserved) or keeps behaviors unmerged when incomparable |
| `#250` | `unfold_loops.ml`: `vstmt_aux` (`Loop`) | `Cil_transform_core_rocq.unroll_annot_fixed` | Live `loop_invs` collected from `sloop`; emits refreshed `AAssert` annotations before each unrolled copy when `ul_plan.ul_copies` carries invariants |
| `#251` | `unfold_loops.ml`: `copy_var` / `collect_unfold_scope` | `Cil_transform_core_rocq.copy_name_fixed` | Live existing formal, local, and global names in scope; picks fresh `_unfold_<suffix>` avoiding all collisions |
| `#252` | `unfold_loops.ml`: `copy_block` / `vstmt_aux` (`Loop`) | `Cil_transform_core_rocq.retarget_fixed` | Live `lab_state` of `sloop.sid`, `snew.sid`, original gotos, and copied gotos; retargets every goto pointing at `sloop` to `snew` |
| `#253` | `inline.ml`: `inline_call` (`vfunc`) | `Cil_transform_core_rocq.inline_req_annot_fixed` | Live callee `requires` across behaviors (guarded by `b_assumes`); emits checked `AAssert` statements on `req_stmt` for every `IA_Assert` result |
<!-- END GENERATED: hooks-1 -->

## 4. Residual TCB Notes

1. **OCaml adapter boundary**: Translation between Frama-C's mutable `Cil_types` AST
   and the pure extracted Rocq datatypes (`cglobal`, `otype`, `fdesc`, `lab_state`,
   `ctr`, `hyp`, `ctype`) is part of the unverified OCaml adapter layer, audited
   line-by-line above and tested by 17/17 paired defect/control reproducers, 4-way
   `gcc`/`clang` C99 oracle checks, `non_eva_patch` non-regression, and 1,655
   upstream Frama-C `ptests`.
2. **Incomparable non-empty `assigns` frames in `#249`**: When default and single
   remaining behavior both specify non-empty `assigns`/`allocation` sets where
   neither is a syntactic subset of the other, `contract_special_float.ml` declines
   to merge and falls back to the sound non-merge path (`default :: [bhv]`), keeping
   both frames active simultaneously.
3. **VLA `sizeof` in `#207`**: Only non-`CConst` `TYPE_SIZEOF` array chains with
   side-effecting dimension expressions take the VLA evaluation path; constant
   contexts (`CConst`) continue to reject VLA calls as required by C99 6.6p6.
4. **OCaml runtime, Dune, Zarith, and Frama-C kernel/Eva/WP**: Standard TCB shared
   with all earlier layers of the 46-core stack (see [../TCB_AUDIT.md](../TCB_AUDIT.md)).
