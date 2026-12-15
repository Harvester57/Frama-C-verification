# `Equality_core`: Formally Verified Model of the Eva Equality Domain

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** The state is a partition of symbolic expressions into equivalence classes, with a dependency map from expressions to memory zones, a modified zone and a reverse index from bases to expressions. A symbolic expression is a constant, a variable or memory read, an address-of, a unary or binary operation or a cast, over scalar types.
>
> **Central types:** `sym_expr` (inductive type, `8` constructors, [`EqTypes.v`](./rocq/EqTypes.v)); `eq_class` (definition, [`EqTypes.v`](./rocq/EqTypes.v)); `eq_set` (definition, [`EqTypes.v`](./rocq/EqTypes.v)); `eq_domain_state` (record, `4` fields, [`EqTypes.v`](./rocq/EqTypes.v)).
>
> **Limits of the model:**
>
> - Expression types are scalar: an integer with width and signedness, a float, or a pointer; aggregate types have no constructor. (`scalar_ty` in [`EqTypes.v`](./rocq/EqTypes.v))
> - Concrete memory maps a base identifier and an offset to an optional scalar value, not to bytes. (`cstate` in [`EqTypes.v`](./rocq/EqTypes.v))
> - The zone written by an assignment is an argument supplied by the caller; the domain state holds no value memory from which to compute it. (`api_eqd_assign` in [`EqApi.v`](./rocq/EqApi.v))
>
> **Operations:** `125` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `6` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `4` class A2, `19` class B, `95` class C; `7` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). Analyses also call `5` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-14` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

`Equality_core` is a Rocq `9.2.0` model and verified implementation of Frama-C `34.0~beta`'s symbolic expression equality abstract domain (`src/plugins/eva/domains/equality/equality.{mli,ml}` + `equality_domain.{mli,ml}`, `974` lines, `-eva-domains equality`). The model is composed over six sibling verified theories (`HptmapVerified`, `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`), proved sound with zero `Admitted` and zero custom axioms, bridged directly to upstream CompCert `3.18` `Clight` / `ClightBigstep`, extracted to OCaml `5.5.2`, and differentially tested against live Frama-C `34.0~beta` and a four-way `gcc` / `clang` C99 oracle. It follows the unified Track B stack of [`../AGENTS.md`](../AGENTS.md).

The proof and differential figures below come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (written by [`./rocq/verify.sh`](./rocq/verify.sh)) and [`./diff/diff_report.json`](./diff/diff_report.json) (written by [`./diff/run_diff.sh`](./diff/run_diff.sh)); [`./tests/test_equality_verified.py`](./tests/test_equality_verified.py) checks the headline figures against both reports.

---

## File Index

| File | Role |
| :--- | :--- |
| [`./rocq/EqTypes.v`](./rocq/EqTypes.v) | Symbolic expressions (`sym_expr`), bit-exact 30-bit hash (`sym_expr_hash`), total order (`sym_expr_cmp`), bit-level `cval`, C99 `==`, `HptmapVerified` Patricia-backed `dep_map` / `eq_set` / `eq_rev_index`, parametric `eq_hc_hooks`, frame theorem (`eval_sym_expr_frame`), partition invariants and concretization |
| [`./rocq/EqPartition.v`](./rocq/EqPartition.v) | Equivalence classes (`eq_class`) and canonical Patricia-backed partitions (`eq_set`), reverse base-to-expression index (`eq_rev_index`), `O(|affected| log N)` indexed zone invalidation (`eqs_kill_zone_indexed_hc`, proved equal to `eqs_kill_zone_hc`), and parametric `*_hc` / `*_fast` lattice laws (`eqs_union_hc`, `eqs_inter_hc`, `eqs_subset_fast`) |
| [`./rocq/EqDomain.v`](./rocq/EqDomain.v) | Equality domain state (`eq_domain_state`) with single-pass `pt_generic_merge_hc` `rev_join_hc`, indexed `eqd_kill_zone_hc`, incremental `eqd_add_dep_hc` (re-indexing only affected base candidates on zone growth), `post`-dep-preserving `eqd_concat_hc`, parametric `*_hc` lattice/transfer/scope/call lifecycle (`eqd_join_hc`, `eqd_narrow_hc`, `eqd_assign_hc`, `eqd_assume_eq_hc`, `eqd_start_call_hc`, `eqd_finalize_call_hc`, `eqd_start_recursive_call_hc`, `eqd_finalize_recursive_call_hc`, `eqd_relate`), plus 6 `_upstream` bug models |
| [`./rocq/EqCexp.v`](./rocq/EqCexp.v) | Typed C-expression AST (`eq_cexp`, `eq_clval`, `eq_coffset`), verified key canonicalization (`eq_encode_cexp`, `eq_encode_clval`), IEEE-754 bit-exact float keying (#117), `AddrOf`/`StartOf` address/dependency extraction (#21), incremental `eq_register_deps_hc`, and scope sentinels (`eq_sentinel`, `eq_zone_of_vars`) |
| [`./rocq/EqApi.v`](./rocq/EqApi.v) | Non-dependent API (`138` exported `api_*` values) and `75` soundness/equivalence theorems |
| [`./rocq/EqCompCertBridge.v`](./rocq/EqCompCertBridge.v) | Direct bridge to upstream CompCert `3.18` (`Integers`, `Floats`, `Values`, `Memory`, `Ctypes`, `Cop`, `Clight`, `ClightBigstep`) |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | `7` catalogued negative witnesses (`17` closed theorems: `5` confirmed live bugs, `2` soundness preconditions) |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for every theorem (`323`/`323`), OCaml extraction directives, extraction of the 36 values Frama-C names (`equality_core_rocq`) |
| [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) | The same directives, extraction of `equality_diff_rocq`, which the differential harness links: 145 roots, the 138 `api_*` values of `EqApi.v` and the 7 other roots of `Extract.v`, so every root of `Extract.v` is one of them |
| [`./rocq/extracted/equality_core_rocq.ml`](./rocq/extracted/equality_core_rocq.ml), [`./rocq/extracted/equality_core_rocq.mli`](./rocq/extracted/equality_core_rocq.mli) | Committed extraction of `Extract.v`, the module Frama-C links (`2,909` and `761` lines) |
| [`./rocq/extracted/equality_diff_rocq.ml`](./rocq/extracted/equality_diff_rocq.ml), [`./rocq/extracted/equality_diff_rocq.mli`](./rocq/extracted/equality_diff_rocq.mli) | Committed extraction of `ExtractDiff.v`, the module the differential harness links (`4,127` and `1,191` lines) |
| [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) | Zarith shim, byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) |
| [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json) | Six-gate offline verification and its report |
| [`./diff/c99_equality_oracle.c`](./diff/c99_equality_oracle.c) | C99 oracle: `84` UB-free programs (`5,355` lines, `8,009` value checks) |
| [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json) | Live differential probe (Parts A to E) and its report |
| [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) | Image `equality-rocq:local` (layers before `LABEL` byte-identical to `Engine_core`) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base audit |
| [`../docs/PLAN_EQUALITY_VERIFIED.md`](../docs/PLAN_EQUALITY_VERIFIED.md) | Architecture and verification plan (completed) |

There are `9` `.v` files: `7` proof files, `Extract.v` and `ExtractDiff.v`.

---

## Scope: 138 Exported Operations

[`./rocq/EqApi.v`](./rocq/EqApi.v) exports `138` `api_*` values. [`./rocq/Extract.v`](./rocq/Extract.v) extracts the 36 values that Frama-C names (`dropin-integration/eva_plugins/verified_equality/verified_equality.ml`: 29 of these operations, the operator tags `EqTypes.unop_tag` and `EqTypes.binop_tag`, and the zone constructors `IntIntervals.insert_itv`, `IntIntervals.itv_of_list`, `MemoryZone.z_bottom`, `MemoryZone.z_top`, `MemoryZone.z_join`) to `equality_core_rocq`; [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) extracts 145 roots to `equality_diff_rocq` under the same directives: all 138 operations, which the differential harness runs, and the 7 other roots of `Extract.v`, so every root of `Extract.v` is a root of `ExtractDiff.v`. Every definition of `equality_core_rocq` appears verbatim in `equality_diff_rocq` (gate 4 of `verify.sh`). The 138 operations, all present in [`./rocq/extracted/equality_diff_rocq.mli`](./rocq/extracted/equality_diff_rocq.mli):

| Group | Count | Content |
| :--- | ---: | :--- |
| `EqTypes` (AST, order, hash, hooks, `cval`, `dep_map`) | 37 | `api_ty_{int,float,ptr}`, `api_{econst_int,econst_float,elvar,elmem,eaddrof,eunop,ebinop,ecast}`, `api_{is_lval,expr_ty,expr_height,expr_is_volatile}`, `api_{scalar_ty_cmp,scalar_ty_eqb,sym_expr_cmp,sym_expr_eqb,sym_expr_hash,zone_eqb}`, `api_{ieee_neg_zero,ieee_is_nan,ieee_is_zero,cval_c99_eq}`, `api_{eq_hc_default,mk_eq_hc_hooks}`, `api_{dep_empty,dep_bindings,dep_find,dep_add,dep_add_hc,dep_remove,dep_remove_hc,dep_join,dep_join_hc,expr_deps}` |
| `EqPartition` (`eq_class` + `eq_set` + `eq_rev_index` + `*_hc`/`*_fast`) | 41 | `api_eq_{pair,mem,add,remove,union,inter,intersects,subset,equal,filter,choose,cardinal}`, `api_eqs_{empty,is_empty,find,contains,mem,classes,unite,unite_hc,union,union_hc,inter,inter_hc,subset,subset_fast,equal,equal_fast,remove_expr,remove_expr_hc,filter_exprs,filter_exprs_hc,kill_zone,kill_zone_hc,kill_zone_indexed,kill_zone_indexed_hc,cardinal,choose}`, `api_rev_{empty,build,build_hc}` |
| `EqDomain` (state, lattice, transfer, calls, relate, `*_hc`, adapter shortcuts) | 48 | `api_state_{make,eqs,deps,modified,rev}`, `api_eqd_{empty,top,prune_empty_deps,add_dep,add_dep_hc,is_included,is_included_hc,join,join_hc,widen,widen_hc,narrow,narrow_hc,concat,concat_hc,kill_zone,kill_zone_hc,assign,assign_hc,assume_eq,assume_eq_hc,find_equivalents,substitute,enter_scope,enter_scope_hc,leave_scope,leave_scope_hc,start_call,start_call_hc,finalize_call,finalize_call_hc,start_recursive_call,start_recursive_call_hc,finalize_recursive_call,finalize_recursive_call_hc,relate}`, `api_eqd_{join_fast_hc,widen_fast_hc,narrow_fast_hc,kill_prune_hc,enter_scope_fast_hc,leave_scope_fast_hc,assume_eq_hc_opt}` |
| `EqCexp` (C-expression key encoding, deps, & sentinels) | 6 | `api_eq_sentinel`, `api_eq_zone_of_vars`, `api_eq_encode_cexp`, `api_eq_encode_clval`, `api_eq_register_deps`, `api_eq_register_deps_hc` |
| Upstream bug models (differential / refutation only) | 6 | `api_eqd_kill_zone_upstream`, `api_eqd_leave_scope_upstream`, `api_eqd_finalize_call_upstream`, `api_eqd_finalize_recursive_call_upstream`, `api_eqs_union_upstream`, `api_eqs_choose_upstream` |

The `6` `_upstream` values are faithful transcriptions of the five confirmed Frama-C `34.0~beta` bugs, exported for differential comparison and formal refutation in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v). They carry no soundness theorem.

---

## Semantics and Design Decisions

- **Bit-level concrete values (`cval`).** Integers carry `(value, bits, signed)`; IEEE-754 floats carry exact bit patterns `(bits64, is_double)`, explicitly distinguishing `+0.0` from `-0.0` and distinct `NaN` payloads; pointers carry `(base, ofs)`.
- **Canonical Patricia partitions (`eq_class`, `eq_set`, `dep_map`, `eq_rev_index`).** Each equivalence class is a strictly ascending `list sym_expr` of length `>= 2` under `sym_expr_cmp`. Partitions (`eq_set`), dependency maps (`dep_map`), and the reverse base-to-expression index (`eq_rev_index`) are backed by `HptmapVerified` canonical Patricia trees (`ptree`) keyed by a pure 30-bit hash `sym_expr_hash` (mixing high IEEE-754 bits so `-0.0` and `+0.0` hash distinctly) with strictly sorted collision-safe association buckets and parametric `eq_hc_hooks` (`intern` + `fast_eq`) so shared subtrees skip work in `O(1)`. Transitive closure (`eqs_unite_hc`, `eqs_union_hc`) updates every member of every merged class coherently, preventing the partition corruption of upstream `Equality.Set.union`.
- **Memory footprints (`ModelVerified`) and indexed invalidation.** `expr_deps` maps expressions to `ModelTypes.zone` using `MemoryZone.z_join`, including pointer-dereference footprints inside `EAddrOf (ELMem ptr _ _)` so `eqd_kill_zone_hc` invalidates `&a[i]` and `&p->f` whenever `i` or `p` is modified, using `eq_rev_index` to touch only expressions whose bases intersect the killed zone (`O(|affected| log N)`).
- **Monotonic `eds_modified` across `KDeleted`.** `eqd_leave_scope` kills deleted-variable expressions from the partition without subtracting their zones from `eds_modified`, so recursive calls mutating a caller's local via pointer cannot lose writes before `eqd_finalize_call`.
- **Precondition guards.** `eqd_assume_eq` requires non-volatile expressions, matching scalar types, and `no_signed_zero_conflict = true` for float types (backed by `cval_c99_eq_bit_eq_safe` and CompCert's `bridge_sem_cmp_eq_sound`). `eqd_assign` requires a non-volatile lvalue destination, non-volatile RHS, matching scalar types, and write-zone disjointness of RHS and indirect lvalue dependencies.

---

## What the Theorems Claim (and Do Not Claim)

**Claimed.**

- Well-formedness preservation (`*_wf`) and exact membership / lattice laws for every `eq_class` and `eq_set` operation (`eqs_subset_refl`, `eqs_subset_trans`, `eqs_subset_antisym`, `eqs_union_sup_l`, `eqs_union_sup_r`, `eqs_inter_subset_l`, `eqs_inter_subset_r`, `eqs_kill_zone_sound`).
- Concretization soundness (`gamma_eq_domain`) for every verified domain operation (`eqd_empty_sound`, `eqd_top_sound`, `eqd_prune_empty_deps_sound`, `eqd_is_included_sound`, `eqd_join_sound_l` / `r`, `eqd_widen_sound_l` / `r`, `eqd_narrow_sound`, `eqd_concat_sound`, `eqd_kill_zone_sound`, `eqd_assign_sound`, `eqd_assume_eq_sound`, `eqd_find_equivalents_sound`, `eqd_substitute_sound`, `eqd_enter_scope_sound`, `eqd_leave_scope_sound`, `eqd_start_call_sound`, `eqd_finalize_call_sound`, `eqd_start_recursive_call_sound`, `eqd_finalize_recursive_call_sound`, `eqd_relate_sound`), their parametric `*_hc` counterparts under `wf_hc_hooks`, indexed partition kill equivalence/soundness (`eqs_kill_zone_indexed_hc_eq`, `eqs_kill_zone_indexed_hc_sound`), C-expression encoding and dependency completeness (`EqCexp.v`), and all `75` `api_*` theorems.
- The concretization is satisfiable: every concrete state is in the concretization of `eqd_empty` and of `eqd_top` (`gamma_eq_domain_empty_total`, `gamma_eq_domain_top_total`, and in the API `api_eqd_empty_sound_total`, `api_eqd_top_sound_total`), and the empty dependency map is sound in every state (`dep_empty_sound`). The dependency half of `gamma_eq_domain` (`dep_map_sound`) constrains only the reads at a non-negative base, the bases a well-formed zone can describe (`gamma_zone_nonneg`); without that guard no dependency map was sound in any state, and every statement taking `dep_map_sound` or `gamma_eq_domain` as a premise held vacuously.
- On the CompCert `3.18` side (`EqCompCertBridge.v`): bit-level value round-trips (`cval` <-> `Values.val`); IEEE-754 `-0.0` vs `+0.0` bit separation in `Floats.Float` / `Floats.Float32` alongside `Cop.sem_cmp Ceq` guard soundness (`bridge_sem_cmp_eq_sound`, `bridge_eval_oeq_true_sound`); `Mem.store` frame separation (`mem_load_store_disjoint`, `eval_expr_store_iff`, `bridge_sassign_sound`); big-step `ClightBigstep.exec_stmt` soundness across `Sskip`, `Sbreak`, `Scontinue`, `Sset`, `Sassign`, `Ssequence`, `Sifthenelse` (with `Oeq` guard), and `Sloop`; plus two end-to-end worked Clight examples (`bridge_example1_transitive_eq`, `bridge_example2_memory_sassign`).

**Not claimed.**

- Nothing is proved directly about Frama-C's OCaml implementation; agreement with live Frama-C is tested differentially.
- No completeness, optimality, or termination/convergence of widening.
- Nothing about the cells of a negative base: `dep_map_sound` does not constrain them, and the frame theorem `eval_sym_expr_frame` takes a well-formed written zone, which contains none of them. The adapter passes Frama-C's `Base.id` as the base identifier (`zid` in [`../dropin-integration/eva_plugins/common/dropin_glue.ml`](../dropin-integration/eva_plugins/common/dropin_glue.ml)): the null base has identifier zero, and variable, allocated, absolute-range and C-logic-variable bases (string literals included, which are global variables) take theirs from Frama-C's shared counter, which starts at one; only Frama-C's placeholder records (`Cil_datatype.Varinfo.dummy`, `Cil_datatype.Logic_var.dummy`) carry minus one. That every base the adapter passes is non-negative is read from the Frama-C sources, not proved.
- The CompCert bridge covers terminating big-step executions (`ClightBigstep.exec_stmt`) on scalar expressions/values and does not cover `Scall`, `Sswitch`, `Sgoto`, or `Out_return`.

---

## Summary of Verified Results

| Item | Value |
| :--- | :--- |
| `verify.sh` | 6/6 gates: `source_hygiene`, `clean_build`, `assumption_audit`, `extraction_hygiene`, `ocaml_compile_and_smoke`, `negative_witnesses_and_report` |
| Proved statements | `559`: `323` Theorems + `236` Lemmas, `0` `Admitted`, `0` custom axioms |
| `Print Assumptions` | `323` theorems audited: `291` closed under the global context, `20` with the 4 standard `Stdlib.Reals` axioms only, `12` with those and CompCert's `Events.external_functions_sem` / `Events.inline_assembly_sem`; `unexpected_axioms: []` |
| Rocq size | `14,315` lines in `9` `.v` files |
| CompCert bridge | `42` theorems + `38` lemmas (`10` closed, `20` Reals-only, `12` with the two `Events` parameters) |
| Negative witnesses | `7` entries, `17` theorems, all closed: `5` `bug` (confirmed live), `2` `precond` |
| Extraction | `equality_core_rocq` (what Frama-C links): the 36 roots of `Extract.v`, `2,909`-line `.ml`, `761`-line `.mli`; `equality_diff_rocq` (what the differential harness links): the 145 roots of `ExtractDiff.v` (the 138 `api_*` values and the 7 other roots of `Extract.v`), `4,127`-line `.ml`, `1,191`-line `.mli`; the same `116` directives, every block of the first module verbatim in the second; no `Obj.magic`, `assert false`, physical equality, mutable reference or float primitive; byte-identical to the committed files |
| C99 oracle (Part A) | `84` programs, `5,355` lines (`8,009` value checks), 4-way byte-identical (`gcc`/`clang`, `-O2`/`-O0`) and ASan/UBSan clean |
| Live Frama-C oracle (Part B) | `oracle_cvalue` control: `8,009`/`8,009` sound (`0` misses); `oracle_eq_formals` and `oracle_eq_none`: `7` buggy programs (Bugs 1 and 2); `oracle_eq_all`: `5` buggy programs (Bug 1) |
| Seeded C99 snippets (Part C) | `100` snippets, `10,000` records, `0` dropped by ASan/UBSan, `0` misses across cvalue and equality `{formals,all,none}` |
| Direct OCaml `Eva__Equality.Set` (Part D) | `2,200` algebraic law checks (`0` failures on non-buggy laws); Bugs 3 (`9`/`200` random hits + deterministic reproducer) and 4 reproduced live; duplicate cache name benign (`subset_equal_cache_poisoned: false`) |
| Extracted `Equality_diff_rocq` (Part E) | All `4` bugs fixed by verified operations and reproduced by `_upstream` variants; `precondition_guards_ok: true`; `4,200` partition law checks (`0` failures); `6,000` concrete soundness checks (`0` failures) |

---

## Frama-C `34.0~beta` Findings

Per Section 1 of [`../AGENTS.md`](../AGENTS.md), no upstream bug report is created in this repository. The four confirmed live defects below are documented for later packaging in the `frama-c` repository.

### Confirmed live defects (4)

All four are reproduced deterministically by [`./diff/run_diff.sh`](./diff/run_diff.sh) on live Frama-C `34.0~beta`, formally refuted in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v), fixed by the verified `Equality_core` operations, and reproduced by the `_upstream` variants in Part E:

1. **Stale `AddrOf` / `StartOf` equalities survive `Modified` kills (`bug_stale_addrof_kill`; `equality.ml:248-252`, `hcexprs.ml:64-67,136-137`).**
   - Diff report IDs: `live_addr_index_stale` (`repro_1_addr_index.c`: `&a[i]` after `i = i + 1`), `live_addr_field_stale` (`repro_2_addr_field.c`: `&ptr->y` after `ptr = &s3`), `live_startof_stale` (`repro_3_startof.c`: `StartOf m[i]` after `i = i + 1`).
   - Impact: Catastrophic C-level soundness failure under default `-eva -eva-domains equality` (`led to bottom without alarms` / `NON TERMINATING FUNCTION`), while cvalue control is sound.
   - Witnesses: `refute_stale_addrof_kill`, `fixed_stale_addrof_kill_satisfies_spec`.
2. **Recursive `unscope` `Memory_zone.diff` drops caller-local writes before `finalize_call` (`bug_recursive_unscope_diff`; `equality_domain.ml:261-265,282-288,501-515`).**
   - Diff report ID: `live_rec_unscope_modified_zone` (`repro_4_rec_unscope.c`).
   - Impact: Catastrophic C-level soundness failure under default `-eva -eva-domains equality -eva-unroll-recursive-calls 2` (`-eva-equality-through-calls formals` and `none`): `leave_scope` subtracts the local variable's zone from `modified_zone`, so `finalize_call` fails to invalidate `x == y` in `pre` (`led to bottom without alarms`). Cvalue control and `-eva-equality-through-calls all` are sound.
   - Witnesses: `refute_recursive_unscope_diff`, `fixed_recursive_unscope_diff_satisfies_spec`, `companion_recursive_unscope_diff_finalize_unsound`.
3. **`Eva__Equality.Set.union` corrupts partition invariant (`bug_union_partition_corrupt`; `equality.ml:320-330`).**
   - Diff report ID: `union_breaks_partition_invariant`.
   - Impact: `transitive_closure.join.add` only collects keys of `equality` rather than all keys of the merged class `eq'`, leaving stale smaller classes in `missing_equalities` and violating `EqSet.subset b (EqSet.union a b)` and associativity (`9`/`200` randomized trials + deterministic reproducer).
   - Witnesses: `refute_union_partition_corrupt`, `fixed_union_partition_corrupt_satisfies_spec`.
4. **`Eva__Equality.Set.choose` returns empty class and crashes `mem` (`bug_choose_empty_dep_only`; `equality.ml:359-360`).**
   - Diff report ID: `choose_returns_empty_and_crashes_mem`.
   - Impact: On a non-empty map containing a dependency-only lvalue (`b = a + 1`), `choose` returns `Equality.empty` (cardinal `0`), and `EqSet.mem (EqSet.choose s) s` raises `Not_found`.
   - Witnesses: `refute_choose_empty_dep_only`, `fixed_choose_empty_dep_only_satisfies_spec`.
5. **Recursive `finalize_call` ignores `Eval.recursion.substitution` (`bug_recursive_subst_finalize`; `equality_domain.ml:480-515`, GH #181).**
   - Live reproducer: `dropin_181_rec_substitution` (`../dropin-integration/reproducers/equality/new_rec_substitution.c`).
   - Impact: Under `-eva-unroll-recursive-calls 2` (`formals` and `none`), a callee write into a caller variable through a pointer lands in `modified_zone` under the renamed copy base, so `finalize_call` fails to invalidate the caller's equality on the original base. Fixed by `eqd_finalize_recursive_call` (`z_revert_subst`).
   - Witnesses: `refute_recursive_subst_finalize`, `fixed_recursive_subst_finalize_satisfies_spec`, `companion_recursive_subst_finalize_both_addr_taken`.

### Documented preconditions (2, not live defects)

- **`precond_float_signed_zero_eq`** (`equality_domain.ml:298-302`): C99 `+0.0 == -0.0` evaluates to true even though bit patterns differ; `eqd_assume_eq` guards float equalities with `no_signed_zero_conflict = true` (`refute_float_signed_zero_eq`, `fixed_float_signed_zero_eq_satisfies_spec`, `companion_float_signed_zero_eq_blocked_when_false`).
- **`precond_volatile_non_equality`** (`equality_domain.ml:386-400`): volatile reads/writes do not establish equalities; `eqd_assign` and `eqd_assume_eq` block volatile expressions (`refute_volatile_non_equality`, `fixed_volatile_non_equality_satisfies_spec`).

### Rejected / benign candidates

- **Bitfield truncation (`s.a = x`)**: Sound in Frama-C `34.0~beta`; CIL inserts a bitfield-attributed cast distinct from the plain cast.
- **Pointer replacement + `Deps` staleness (`p = q; r = *p; p = &b; a = 99;`)**: Sound; `Deps` maps `*p -> {p, a}`.
- **IEEE-754 `-0.0`/`+0.0`, `NaN`, signed/unsigned casts**: Sound; `incompatible_zeros` guards both `float` and `double`.
- **Duplicate `PersistentCache "Equality.Set.subset"` name (`equality.ml:106,115`)**: Cosmetic only; `Hptmap.binary_predicate` allocates separate tables (`subset_equal_cache_poisoned: false`).

---

## Reproducible Commands (Windows PowerShell)

Run from the repository root. No `-v` bind mount is used ([`../AGENTS.md`](../AGENTS.md), Section 2).

```powershell
# 1. Build the proof image (one time)
docker build -f equality-verified/docker/Dockerfile.rocq -t equality-rocq:local equality-verified

# 2. Replay the proofs offline: stage the domain next to its six sibling theories
$stage = Join-Path $env:TEMP "equality-stage"
Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
New-Item -ItemType Directory -Force $stage | Out-Null
Copy-Item -Recurse equality-verified (Join-Path $stage "equality-verified")
foreach ($d in "hptmap-verified", "ival-verified", "fval-verified", "offsetmap-verified", "cvalue-verified", "model-verified") {
  New-Item -ItemType Directory -Force (Join-Path $stage $d) | Out-Null
  Copy-Item -Recurse (Join-Path $d "rocq") (Join-Path $stage "$d/rocq")
}
$cid = docker create --network=none --entrypoint bash equality-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/equality-verified/rocq && bash verify.sh"
try {
  docker cp "$stage/." "${cid}:/tmp/src"
  docker start -a $cid
  docker cp "${cid}:/tmp/work/equality-verified/rocq/rocq_report.json" equality-verified/rocq/rocq_report.json
} finally {
  docker rm -f $cid | Out-Null
}

# 3. Host tests and linters
$env:PYTHONIOENCODING="utf-8"
python -m pytest equality-verified/tests -n auto
python -m ruff check equality-verified/tests
python -m ruff format --check equality-verified/tests
python -m mypy equality-verified/tests

# 4. Offline proof replay and live differential probe through the test suite
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest equality-verified/tests -n 2
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

---

## Limitations

- The model is standalone: it is not wired into Frama-C's Eva plugin, and its correspondence with upstream OCaml is checked by differential testing rather than verified compilation of Frama-C itself.
- The CompCert bridge covers terminating big-step Clight executions on scalar values and does not cover `Scall`, `Sswitch`, `Sgoto`, or `Out_return`.
- The trusted computing base is audited in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).
