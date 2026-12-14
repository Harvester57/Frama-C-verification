# Trusted Computing Base Audit: `wp_gap_v9_patch` (Drop-In v9a -- Stage 49 WP Gap Wiring)

This audit documents the unverified OCaml glue and patch boundary connecting all **9 confirmed Stage 49 live defects** (`#422`--`#429` plus `#288` default `Typed` root cause) from `WpGap_core` ([`../../wp-gap-verified/README.md`](../../wp-gap-verified/README.md)) into Frama-C `35.0~~dev` (`438c6df4c2`) as an additive 12th layer on top of the 11-layer 46-core stack (`kernel_patch` + `engine_patch` + [`../non_eva_patch/README.md`](../non_eva_patch/README.md) + [`../v4_patch/README.md`](../v4_patch/README.md) + [`../v5_patch/README.md`](../v5_patch/README.md) + [`../hptmap_kernel_patch/README.md`](../hptmap_kernel_patch/README.md) + [`../v6_patch/README.md`](../v6_patch/README.md) + [`../eva_ext_patch/README.md`](../eva_ext_patch/README.md) + [`../eva_core_v7_patch/README.md`](../eva_core_v7_patch/README.md) + [`../wp_full_v8_patch/README.md`](../wp_full_v8_patch/README.md) + [`../cil_acsl_full_v8_patch/README.md`](../cil_acsl_full_v8_patch/README.md)).

## 1. Extracted Core Provenance & Hygiene

[`./apply_wp_gap_v9_patch.sh`](./apply_wp_gap_v9_patch.sh) creates `src/verified_wp_gap_cores/` at patch time by copying `wp_gap_core_rocq.{ml,mli}` read-only from [`../../wp-gap-verified/rocq/extracted/`](../../wp-gap-verified/rocq/extracted/) and `zarith_shim.ml` read-only from [`../../fval-verified/rocq/zarith_shim.ml`](../../fval-verified/rocq/zarith_shim.ml), compiled as `frama-c.verified_wp_gap_cores` (`(libraries zarith)` via [`./verified_wp_gap_cores.dune`](./verified_wp_gap_cores.dune)). Zero extracted `.ml`/`.mli` files are vendored or edited inside `dropin-integration/`.

| Core | Stage Directory | Extracted Module | `.ml` LoC | `.mli` LoC | `Obj.magic` | `assert false` | `==` | Mutable refs |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `WpGap_core` | [`../../wp-gap-verified/README.md`](../../wp-gap-verified/README.md) | `Wp_gap_core_rocq` | 1,909 | 534 | 0 | 0 | 0 | 0 |

## 2. Upstream Patch Surface & Composition Disjointness

Every file modified by `wp_gap_v9_patch` resides strictly under `plugins/wp/src/` (`12` files total; zero edits to `src/lib/dune`, `src/lib/arithmetic/`, `src/kernel/`, `plugins/eva/`, `plugins/region/`, `src/lib/qed/`, or `share/libc/`). The four sub-patches are 100% pairwise file-disjoint:

1. [`./patches/wp_gap_dune.patch`](./patches/wp_gap_dune.patch) (`1` file): `plugins/wp/src/dune`.
2. [`./patches/wp_gap_memory.patch`](./patches/wp_gap_memory.patch) (`5` files): `plugins/wp/src/{MemoryContext.ml,RefUsage.mli,RefUsage.ml,Factory.ml,MemVar.ml}`.
3. [`./patches/wp_gap_logic.patch`](./patches/wp_gap_logic.patch) (`4` files): `plugins/wp/src/{Cvalues.ml,LogicSemantics.ml,TacBitrange.ml,wpRTE.ml}`.
4. [`./patches/wp_gap_import_driver.patch`](./patches/wp_gap_import_driver.patch) (`2` files): `plugins/wp/src/{Why3Import.ml,driver.ml}`.

Additive overlaps with preceding layers are strictly bounded to three WP files:
- `non_eva_patch` and `v4_patch`: `plugins/wp/src/dune`.
- `wp_full_v8_patch`: `plugins/wp/src/Factory.ml` and `plugins/wp/src/MemVar.ml`.
- Zero overlap with `kernel_patch`, `engine_patch`, `v5_patch`, `hptmap_kernel_patch`, `v6_patch`, `eva_ext_patch`, `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, or `eva_gap_v9_patch`.

## 3. Live-Data Rocq Hook Traceability Matrix

Every patched site marshals live Frama-C WP structures directly into `Frama_c_verified_wp_gap_cores.Wp_gap_core_rocq` and consumes the verified return value directly. Across all four sub-patches there are **zero** `unit -> bool` constant probes (in particular `api_refusage_288_is_heap` is never called), **zero** hardcoded dummy witnesses, **zero** `ignore` calls on Rocq outputs, and **zero** identical-branch dead code.

<!-- BEGIN GENERATED: hooks-1 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Extracted Rocq Symbol(s) (Live Inputs) | Live Behavior Fixed |
| :--- | :--- | :--- | :--- |
| `#422` | `plugins/wp/src/MemoryContext.ml` (`main_separation`) | `Wp_gap_core_rocq.api_caveat_main_sep` (live `l_zones` and `nullable` byte sizes from `Cil.bytesSizeOf`) | Emits unguarded pairwise core separation (`\separated(q, &g)`) alongside nullable-guarded separation clauses whenever `nullable_args` is non-empty, rejecting aliasing calls under `Caveat -wp-check-memory-model`. |
| `#423` | `plugins/wp/src/Cvalues.ml` (`subset`) | `Wp_gap_core_rocq.api_ptr_subset` (live concrete `(base_id, lo, hi)` segments extracted via `MemAddr.base`/`MemAddr.offset` and element stride) | Decides bounded concrete pointer-set union inclusion via `api_ptr_subset` and encodes symbolic unions pointwise (`forall x in s, exists t in rb, x in t`) instead of unsound exists-branch inclusion. |
| `#424` | `plugins/wp/src/LogicSemantics.ml` (`Ppointer_comparable`) | `Wp_gap_core_rocq.api_ptr_comparable` (live `M.is_null`, `M.valid sigma OBJ`, and `M.loc_eq (M.base_addr ...)` outcomes) | Enforces valid-object-pointer-or-NULL on both operands plus `is_null a \/ is_null b \/ base a = base b`, eliminating false `\false` proofs on `(&x, NULL)` and false validity of OOB `(&a[0]+10, &a[0])`. |
| `#425` | `plugins/wp/src/TacBitrange.ml` (`land_leq`) | `Wp_gap_core_rocq.api_bitrange_land_leq_cond` (live `positive`, `es` constant/symbolic operand list, and `Z.t` bound `n`) | Evaluates concrete bounds directly and requires `F.p_all is_negative es` (instead of `F.p_any`) when `~positive:false`, rejecting `(-1 & 1) <= 0` and `(-6 & 0) <= -5`. |
| `#426` | `plugins/wp/src/wpRTE.ml` (`generator`, `generate`, `missing_guards`) | `Wp_gap_core_rocq.wprte_missing_fixed` (live `RteGen.Options`/`Kernel` flags and per-kind `RteGen.Generator.*.is_computed kf` callbacks) | Queries `RteGen.Generator.Finite_float.is_computed` for `"special float"` instead of `Float_to_int.is_computed`, generating `\is_finite`/`is_nan_or_infinite` guards and emitting `Missing RTE guards` warnings accurately. |
| `#427` | `plugins/wp/src/RefUsage.ml` (`param`) and `plugins/wp/src/LogicSemantics.ml` (`logic_lval`) | `Wp_gap_core_rocq.wg_refusage_param_fixed` (live `ref_access` and `arg_model` from `Loc_var`/`Val_var`/`E`) | Preserves caller `&x` (`ByAddr`) when a callee formal has `ByAddr` spec usage and resolves `&p` on formal parameters at call sites to the formal's C stack slot `M.cvar x` instead of aborting with `Address of logic value`. |
| `#428` | `plugins/wp/src/Why3Import.ml` (`lt_of_ts`) | `Wp_gap_core_rocq.rec_ddata_entries_fixed`, `count_nat` (live dense `tysymbol` IDs for `ts`, `env.tenv`, and constructor arguments `cs`) | Inserts `ts -> lti` into `env.tenv` before traversing constructor argument types `cli_of_constr`, eliminating duplicate type definitions and `"already defined"` aborts on recursive `Ddata` types. |
| `#429` | `plugins/wp/src/driver.ml` (`kind`) | `Wp_gap_core_rocq.driver_kind_fixed` (live `ATBool`/`ATInt`/`ATReal`/`ATOther` tokens) | Maps `BOOLEAN` to `LogicBuiltins.B` instead of `A`, enabling external driver lookup for boolean-typed logic functions. |
| `#288` | `plugins/wp/src/RefUsage.ml` (`E.cup_differ`, `compute_usage`, new `get_verified`), `plugins/wp/src/RefUsage.mli` (`get_verified`), `Factory.ml` (`refusage_param`), `MemVar.ml` (`Make.cvar`) | `Wp_gap_core_rocq.refusage_fixed`, `tu_global_addrof`, `ra_cup`, `place_of_access` (live translation-unit `fn_usage_info list` built from `Globals.Vars`/`Globals.Functions` and `cfun`) | Fixes the upstream `RefUsage.compute_usage` fixpoint (`fixpoint state_fp.redo` + structural `Xmap.equal (=)` in `E.cup_differ` preventing recursion loops), promotes TU-wide address-taken globals to `ByAddr`/`VP_HEAP` under `Typed` (and callee-reachable `&x` under `Caveat`), and dispatches `MemVar.cvar` placement via `place_of_access`. |
<!-- END GENERATED: hooks-1 -->

## 4. Implementation Notes & Residual Unverified Adapter Trust Assumptions

- **AST/term/graph marshaling between Frama-C WP and `Wp_gap_core_rocq`.** Each hook translates live Frama-C `Cil_types`, `Qed.Term.term`, `Why3.Ty.tysymbol`, `RefUsage.access`/`model`, and `RteGen` callbacks into the extracted Rocq algebraic types and interprets the verified return value back into Frama-C.
- **Bounded concrete fast path with exact symbolic fallback (`#423`, `#424`, `#425`).** For `Cvalues.subset`, `api_ptr_subset` handles bounded concrete segments (`span <= 256`) and falls back to the exact pointwise quantified union formula for unbounded or symbolic ranges. For `LogicSemantics.Ppointer_comparable`, `api_ptr_comparable` decides concrete pointer-comparability outcomes and emits the equivalent symbolic conjunction (`wg_ptr_comparable_fixed_spec`) when operands remain symbolic.
- **Structural equality in `RefUsage.E.cup_differ` (`#288`).** Fixing upstream's `fixpoint state_fp.todo` bug (`RefUsage.ml:787`) exposed that upstream `E.cup_differ` (`RefUsage.ml:101`) tested physical equality `not (r == e1)` on `Qed.Mergemap.union` (which allocates new list nodes in `Lmap.union`), causing non-termination on recursive call graphs (`clusters.i`, `decreases.i`). Switching `E.cup_differ` to structural `not (Xmap.equal (=) r e1)` restores guaranteed termination of the finite-height `RefUsage` fixpoint.
- **Call-site formal address resolution (`#427`).** In addition to fixing `RefUsage.param ByAddr` via `wg_refusage_param_fixed` (which ensures `&x` in the caller receives `ByAddr` for soundness), `LogicSemantics.logic_lval` resolves `&p` on C formal parameters (`lv.lv_origin = Some x when x.vformal`) at call sites to `M.cvar x`, eliminating the `"Address of logic value"` abort when instantiating callee preconditions referencing `&p`.
