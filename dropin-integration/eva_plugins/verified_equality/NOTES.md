# verified-equality: adapter notes

Adapter: [`./verified_equality.ml`](./verified_equality.ml). Core: `Equality_core_rocq` (extracted from [`../../../equality-verified/rocq/EqApi.v`](../../../equality-verified/rocq/EqApi.v)). Reproducers: [`../../reproducers/equality/`](../../reproducers/equality/) ([`cases.json`](../../reproducers/equality/cases.json)).

Registered as `verified-equality` with `Eva.Domain.register_functor`, priority 9, like the native `equality` domain. It is a functor over the value abstraction, as the native one, because it reads the cvalue component of values (singleton checks, pointer comparability, signed zeros, origins). The domain state is the core's `eq_domain_state` (Patricia partition `eds_eqs`, Patricia dependency map `eds_deps`, modified zone `eds_modified`, and derived reverse base-to-expressions index `eds_rev`).

Line numbers below refer to `verified_equality.ml` as written with these notes.

## (a) Conversions, and what is not computed by the core

### Computed by the core

| Eva operation | Core function | Adapter line |
| :--- | :--- | ---: |
| `top`, `empty` | `api_eqd_top`, `api_eqd_empty` (with `Zone_hc`-interned modified zones), `api_eqd_prune_empty_deps` | `top_state`, `empty_state` |
| `is_included`, `join`, `widen`, `narrow` | `api_eqd_is_included_hc`, `api_eqd_join_hc`, `api_eqd_widen_hc`, `api_eqd_narrow_hc` | `Internal` |
| kills (`assign` destination, `logic_assign`, Mem_exec `overwrite`) | `api_eqd_kill_zone_hc KModified` (indexed via `eds_rev`; inside `api_eqd_assign_hc` for assignments) | `kill`, `assign`, `logic_assign`, `overwrite` |
| `assign` (guard on the dependencies of the right expression and of the address of the left lvalue, union) | `api_eqd_assign_hc` | `assign` |
| `assume` on `e1 == e2` / `!(e1 != e2)` (volatile, scalar type and signed-zero guards, union) | `api_eqd_assume_eq_hc` | `assume` |
| incremental registration of memory footprints | `api_eqd_add_dep_hc` | `register_deps` |
| equivalents of an expression (`extract_expr`, `extract_lval`, `reduce_further`) | `api_eqd_find_equivalents` (guarded by O(1) `api_eqs_is_empty` fast path) | `coop_eval`, `extract_expr`, `extract_lval`, `reduce_further` |
| `show_expr` | `api_eqs_find` | `show_expr` |
| `enter_scope`, `leave_scope` | `api_eqd_enter_scope_hc`, `api_eqd_leave_scope_hc` (`KDeleted`, the modified zone is kept) | `enter_scope`, `leave_scope` |
| `start_call`, non-recursive (modes `all` / `formals` / `none`) | `api_eqd_start_call_hc` (starting from `empty_state` in `formals`/`none` modes so Mem_exec keys stay canonical) | `start_call` |
| `start_call`, recursive | `api_eqd_start_recursive_call_hc` (models `substitution` and `base_withdrawal`, kills frame bases in `CallISCaller`, starts from `eqs_empty` in `formals`/`none`) | `start_call` |
| `finalize_call`, non-recursive | `api_eqd_finalize_call_hc` (concat for `formals`/`none`) | `finalize_call` |
| `finalize_call`, recursive | `api_eqd_finalize_recursive_call_hc` (kills frame bases in `post`, translates `eds_modified post` back through reverted `substitution` via `z_revert_subst`, then delegates to `eqd_finalize_call_hc`; fixes #181) | `finalize_call` |
| `relate` (Mem_exec) | `api_eqd_relate` (`BSFin []` when no equalities are tracked, `BSTop` otherwise) | `relate` |
| expression comparison & hash | `api_sym_expr_eqb` / `Sym_hc` (bit-exact `Int64.bits_of_float`, `-0.0 <> +0.0`) | `Sym_hc` |

### Conversions (adapter TCB)

- **Zones** (`zone_of`, `Zone_hc`, `ZoneMemo`): `Memory_zone.Top (Top, _)` -> `z_top_hc`; `Top (Set s, _)` -> `ZTop (BSFin sorted ids, 0)`; `Map` -> sorted `ZMap` with non-empty intervals folded via `insert_itv`, hash-consed in `Zone_hc` (`Weak.Make` + `Ephemeron.K1` tags) and memoized per `Memory_zone.t` via `ZoneMemo` (`Ephemeron.K1`). Origins are not modelled (0). Base ids come from `Dropin_glue.zid` (`Base.id`).
- **Scope sentinels** (`sentinel`, `zone_of_vars`, 219-235): every variable gets a sentinel bit at offset -1 of its base. No write reaches it (writes are valid bits, offsets >= 0). Scope zones (`enter_scope`, `leave_scope`, recursive `start_call`, the recursion fallback) add the sentinels of their variables. The sentinel is the footprint of the variable's address (below).
- **Types** (`ity`, `sty_opt`, 245-262): integer kinds -> `TyInt (bits, signed)`, except `_Bool` -> `TyInt (1, false)` (so that `(_Bool)x` and `(unsigned char)x` are different keys); `float` / `double` -> `TyFloat false/true`; pointers -> `TyPtr`. `long double`, `_Float32`/`_Float64`, aggregates and types carrying the bitfield attribute are not translated.
- **Expressions** (`tr_exp` and friends, 324-423). The adapter does not use the native `Hcexprs` at all (no `HCE`, no `HCESet`, no `syntactic_lvalues`, no `replace`, no `HCEToZone`/`BaseToHCESet`). Each Eva expression is translated to the core's `sym_expr`:
  - constants: `CInt64` -> `EConstInt (z, bits, signed)`; `CReal (f, FDouble|FFloat)` -> `EConstFloat (Int64.bits_of_float f, is_double)`, the IEEE-754 bit pattern, so `-0.` and `+0.` (and NaN payloads) are different keys (fix of #117); `CEnum` -> its constant; `CTopInt` (unknown integer), `CChr` and long-double constants are not translated;
  - unary and binary arithmetic, comparisons, bitwise operators and casts map one to one to `EUnOp`, `EBinOp`, `ECast` with the result type; `LAnd`, `LOr`, `MinusPP`, `SizeOfArray` are not translated;
  - a plain scalar variable `x` -> `ELVar (id x, ty, volatile)`; every other scalar lvalue -> `ELMem (address, ty, volatile)`;
  - addresses are explicit bit-level arithmetic over a 0-bit integer type `aty` (240) that no C type maps to: the base address of `x` is `ECast (TyPtr, ELVar (id x, aty, false))` (a marker key, never a C expression), `Field f` adds `fieldBitsOffset f`, `Index i` adds `i * bitsSizeOf elt`, `PlusPI`/`MinusPI` add or subtract `i * bitsSizeOf pointee`, and `AddrOf`/`StartOf` give the address cast to `TyPtr` (`as_ptr`, 287) so it has the type of the pointer it is assigned to. The key of an address therefore contains every lvalue the address depends on (index variables, pointers): this is what makes the core kill `&a[i]`, `&ptr->y` and `m[i]` when `i` or `ptr` is written (fix of #21). Bitfield lvalues are not translated.
  - The property the adapter relies on (not proved): two Eva expressions with the same key have the same concrete value. It holds for the translation above because constants are bit-exact, lvalue keys carry the scalar type that determines how the cell is read, and addresses are computed in bits (two lvalues with the same key have the same address and read type). Distinct keys with equal values (for instance `&a[i]` and `a + i`) only lose precision.
- **Dependency footprints** (`lval_zone`, `register_deps`, 491-517), as the native `add_one_dep`: a plain variable -> `Locations.zone_of_varinfo`; any other read lvalue -> `Eva_ast.PreciseDepsOf.zone_of_exp` of the lvalue in the current valuation. All read lvalues of a translated expression are registered (the native domain registers only the outermost lvalues, but the core's `expr_deps` recomputes the footprint of an expression from the footprints of its lvalue nodes). The base marker of a variable gets the variable's scope sentinel: the address is constant, so any zone is a sound footprint; this one makes scope exit remove the addresses of a dead local, as the native `Deleted` kill does, while no write to the variable (for instance to another field or element) kills them.
- **Reverse table** (`reverse`, `RevSymTbl`): the core stores keys only; to evaluate a class member with the oracle, the adapter keeps, for each live interned key, the first Eva expression translated to it in an `Ephemeron.K1` table so unreachable expressions are GC'd. It replaces `HCE.to_exp`. A member without an entry is skipped (no reduction).
- **Weak hash-consing & Datatype (`Sym_hc`, `Zone_hc`, `Eqs_hc`, `Dep_hc`, `Rev_hc`, `cmp_state`, `equal_state`, `hash_state`)**: `HptmapVerified` Patricia nodes (`eds_eqs`, `eds_deps`, `eds_rev`) and leaves (`sym_expr`, `zone`) are hash-consed via `Weak.Make` with lazy `Ephemeron.K1` unique integer tags and allocation-free O(1) `node_hash`. `equal_state`, `cmp_state`, and `hash_state` operate in O(1) directly on the canonical tags of `(eds_eqs, eds_deps, eds_modified)` with zero `api_dep_bindings` tree flattening, deliberately ignoring the derived `eds_rev` index so harmless stale index entries never affect Datatype consistency.
- **Option** `-eva-equality-through-calls` / `-eva-equality-through-calls-function` read as in the native domain (`call_init_state`); an unknown value (native `assert false`) is read as `formals`.

### Not computed by the core (native Eva logic kept, or sound fallback)

| Place | Choice | Line |
| :--- | :--- | ---: |
| Eva-side preconditions of `assign`: aggregate destination, indeterminate copy (uninitialized or escaping), volatile accesses in the valuation, singleton value at a singleton location | native checks kept (the last one is a native precision/performance heuristic); on failure the core still kills the written zone | 628-640 |
| Eva-side preconditions of `assume`: pointer comparability (`Cvalue_forward.are_comparable`), volatile accesses, scalar type, singleton cases | native checks kept; the signed-zero fact `not (incompatible_zeros ...)` is computed from cvalue and passed to the core as `no_signed_zero_conflict` (the core decides whether it matters, for float types) | 590-599, 676-690 |
| expression translation and constant folding | `Eva_ast.const_fold` (native) before translation, as the native domain; untranslatable expressions -> no equality (sound) | 410-423 |
| footprints | `Eva_ast.PreciseDepsOf.zone_of_exp`, `Locations.zone_of_varinfo`, `Locations.enumerate_valid_bits Write`, `Memory_zone.of_bases` (native) | 491-499, 628, 736, 757 |
| `coop_eval`: narrowing of the oracle results, `imprecise_origin`, alarms | native narrowing; returns `Alarmset.all` in every case. The native domain returns `Alarmset.none` once an equivalent is evaluated, which the domain product's `Alarmset.inter` turns into the erasure of cvalue's `!\dangling` / `\initialized` statuses after `free` or the end of a pointed local's scope (issue #198; fix proved in `eva-glue-verified`, theorem `fixed_eq_coop_eval_preserves_alarms`) | 537-561 |
| `reduce_further` | uses `Eva_ast.Exp.equal` (OCaml float `=`) only to skip the queried expression itself; skipping an equivalent is sound | 561-571 |
| `filter`, `reuse`, `project` (Mem_exec) | `Domain_builder.Complete` defaults (identity, `previous_output`, top), as the native domain | 461 |
| `update`, `initialize_variable`, `initialize_variable_using_type`, `backward_location`, `evaluate_predicate`, `reduce_by_predicate`, ACSL extensions, loops | identity / `Complete` defaults, as the native domain (no ACSL predicate is modelled by the core) | 600, 744-745 |
| native `replace` on `Modified` kills (substituting an equivalent lvalue for the written one inside terms) | not modelled by the core: such terms are removed (precision only) | - |
| `eqd_is_included` | the core compares partitions and modified zones, not dependency maps (native also checks `Deps.is_included`); probed with a loop whose pointer target set grows while an equality on `*p` persists: same statuses as native and cvalue (all Unknown). Residual gap of the core's lattice, not observed live | 455 |

Fast path: unconditional physical equality `( == )` is passed to `api_mk_eq_hc_hooks` as the verified `fast_eq` / `val_eq` callbacks and used for `a == b` short-circuits in `Internal.{is_included,join,widen,narrow}` (proved sound in Rocq via `wf_hc_hooks`, no `DROPIN_FAST_PATH` environment gate needed). No `Obj.magic`, no `assert false`.

## (b) Defect locus and live results

All runs: `frama-c -no-unicode -load-module dropin_common.cmxs,verified_equality.cmxs file.c -eva -eva-domains cvalue,<D> <args> -then -report-csv`, Frama-C 34.0~beta; the cases were replayed with `plugin_bench.py replay` (10/10 cases meet their expectations on both sides). Every program was also run concretely (gcc -O0, clang -O2, clang ASan+UBSan: identical output, no report).

| Issue | Case | Defect locus | Native | Verified | cvalue only |
| :--- | :--- | :--- | :--- | :--- | :--- |
| #21 | `21_addr_index.c` (line 21) | `equality.ml:248-252` + `hcexprs.ml:64-67,136-137`: native kill of `AddrOf`/`StartOf` terms. Replaced: kills are the core's `eqs_kill_zone` over `expr_deps`, and address keys contain their index/pointer lvalues | Invalid or unreachable (bottom without alarm) | Unknown | Unknown |
| #21 | `21_addr_field.c` (line 21) | same | Dead (bottom) | Valid | Valid |
| #21 | `21_startof.c` (line 20) | same | Invalid or unreachable (bottom) | Unknown | Unknown |
| #21 control | `21_control_addr.c` (lines 20, 23) | classes `{t, a[i]}` and `{p, q, &a[i]}` with `i` unchanged | Valid, Valid | Valid, Valid | Unknown, Unknown |
| #22 | `22_rec_unscope.c` (line 25), `-eva-unroll-recursive-calls 2` | `equality_domain.ml:261-265,282-288,501-515` (`Memory_zone.diff` of the modified zone at scope exit). Replaced: scope exit is the core's `eqd_leave_scope` (modified zone kept), call exit the core's `eqd_finalize_call` | Dead (bottom) | Valid | Valid |
| #22 control | `22_control_rec.c` (line 33), same option | class `{g1, g2}` restored by `finalize_call` after recursive calls | Valid | Valid | Unknown |
| #181 (see (d)) | `new_rec_substitution.c` (line 28), same option; issue [#181](https://github.com/Harvester57/Frama-C-verification/issues/181) | `equality_domain.ml:480-515`: `finalize_call` ignores `Eval.recursion.substitution`. Replaced in the adapter by the core's `api_eqd_finalize_recursive_call` (`z_revert_subst`, proved sound by `api_eqd_finalize_recursive_call_sound` and refuted upstream by `refute_recursive_subst_finalize`) | Invalid or unreachable | Unknown | Unknown |
| #23 | `23_union_concat.c` (line 36), role `not-reproduced` | `equality.ml:320-330` (`Equality.Set.union`, reached by `concat` in `finalize_call` and by `narrow`). Replaced in the adapter by the core's `eqs_union` (inside `eqd_concat` / `eqd_narrow`) | Valid | Valid | Unknown |
| #117 | `117_signed_zero.c` (line 24), `-warn-special-float none` | `hcexprs.ml:24-56,74-90` with the derived float `=` of `eva_ast_types.ml`. Replaced: the adapter does not hash-cons Eva expressions; keys are core `sym_expr` with bit-pattern float constants | Invalid or unreachable | Unknown | Unknown |
| #117 control | `117_control_same_zero.c` (line 24), same option | same `-0.` constant: one key, class `{w, t, a * -0.}` | Valid | Valid | Unknown |

- #21, #22, #117 and #181 are all eliminated in live Eva by the verified core and the key representation: the verified runs reach the assertion with a sound status, the native runs reach bottom or a false Invalid on concretely true assertions. For #181, `api_eqd_finalize_recursive_call` translates `eds_modified post` from renamed copy bases back to original caller bases (`z_revert_subst`), so even when both variables in an equality class are address-taken (neither in `withdrawal`), writes through pointers to the caller frame invalidate the caller's equality. Each issue has a control where the verified domain proves what only an equality domain proves (cvalue alone gives Unknown) and agrees with native.
- #22 was also checked with `-eva-equality-through-calls none` (native Dead, verified Valid) and `all` (both Valid, as documented in the issue).
- #23 does not reproduce in whole-program Eva on this image: the program builds, after the call, exactly the caller/callee classes of the deterministic Part D reproducer, and the native `Equality.Set.union` merges them correctly (dumped with `-eva-msg-key d-equality`: `{g2 = g3 = g0 = g4 = g2 + g3 = g3 + g4 = g0 + g1}`), with `formals` and with `none`. The corruption depends on the iteration order of hash-consed terms, which this analysis did not hit; it stays a library-level defect (Part D of `equality-verified/diff`). The case is kept with the observed statuses; the verified domain proves the assertion too (the merged class is needed: cvalue alone is Unknown).
- #117 and the Inout_sign_core Hcexprs model. The owner preferred keying equalities on `Inout_sign_core_rocq`'s verified Hcexprs model (`HcexprsSpec.v`, `exp_eqb_fixed`, `hashcons_fixed`). It was evaluated and not used, because it does not fit the Equality core: the core's state is keyed on its own `sym_expr`, so a second expression model would need an unproved translation between the two; and the Hcexprs model has no scalar types, no volatility, no struct fields, a single float format, and collapses most binary operators into `BOtherOp` tags, so it cannot by itself tell apart expressions whose values differ (for instance `(int)x` and `(unsigned)x`, or `s.f` and `s.g`). The property that fixes #117, comparison of floating-point constants by bit pattern, is provided by the Equality core's own `sym_expr_cmp` on `EConstFloat` (proved `sym_expr_cmp_eq`: `Eq` iff structurally equal, bits as `Z`), which is the comparison used for every class, dependency map and lookup of the domain. What remains native around expressions: `Eva_ast.const_fold` (it builds the `-0.`/`+0.` constants correctly; the defect was in their comparison), the translation itself (adapter TCB), `Eva_ast.Exp.equal` in `reduce_further` (only to skip the queried expression, sound), and the reverse table standing in for `HCE.to_exp`. Nothing of `hcexprs.ml` is used.

## (c) Precision versus native

On every control the verified domain is as precise as native. On a small mixed program (struct field read after a write to another field, array element after a write to another element, pointer dereference, integer cast, float equality, loop, recursion; three call modes) the verified domain proves the same assertions as native except one:

- Caller locals across a recursive call (`formals`/`none` modes): `x = v ? 1 : 2; y = x; f(n - 1, ...); if (x == 1) assert y == 1;` inside the recursive `f`. Native proves it, verified gives Unknown (cvalue Unknown). Native keeps `x == y` only through the #22 mechanism (its `leave_scope` subtracts the callee frame's `x`, `y`, same varinfos, from the modified zone), which is exactly what makes `22_rec_unscope.c` unsound when the callee does write the caller's `x`. The core keeps the modified zone monotone (`eqd_leave_scope`) and translates modified copy bases back to original bases (`eqd_finalize_recursive_call`), so the caller's `x == y` is dropped when the callee modifies `x`/`y`: the price of both fixes.

Other differences, not visible on these programs:

- Native `replace` keeps terms such as `g2 + g3` after a write to `g3` by rewriting them to `g2 + g2` when `g2 == g3`; the verified domain drops them.
- Mem_exec: `relate` returns top on states with equalities, so the cache is not used for calls made in such states (performance only).
- Expressions with `&&`, `||`, pointer differences, `long double`, bitfields, character constants or `CTopInt` are not tracked (native tracks them).

## (d) New Frama-C defect, tracked as issue #181

**Recursion substitution ignored by the equality domain's `finalize_call`** (`equality_domain.ml:480-515`), reproducer [`../../reproducers/equality/new_rec_substitution.c`](../../reproducers/equality/new_rec_substitution.c):

```sh
frama-c -no-unicode new_rec_substitution.c -eva -eva-domains cvalue,equality -eva-unroll-recursive-calls 2            # assertion d >= 97: invalid
frama-c -no-unicode new_rec_substitution.c -eva -eva-domains cvalue,equality -eva-unroll-recursive-calls 2 -eva-equality-through-calls none   # invalid
frama-c -no-unicode new_rec_substitution.c -eva -eva-domains cvalue,equality -eva-unroll-recursive-calls 2 -eva-equality-through-calls all    # unknown (sound)
frama-c -no-unicode new_rec_substitution.c -eva -eva-unroll-recursive-calls 2                                          # unknown (cvalue control)
```

- Concretely the program prints `d=97` (gcc -O0, clang -O2 and clang ASan+UBSan agree) and the assertion `d >= 97` holds in every execution.
- With `formals` (default) and `none`, the native domain keeps the caller's class `{a = b}` across the recursive call `f(0, a, b, &a)` although the callee stores 99 into the caller's `a`: `Frama_C_show_each` after the call gives `a in {1; 2}`, `d in {-1; 0; 1}` (cvalue alone: `a in {1; 2; 99}`, `d in {-1; 0; 1; 97; 98}`), and the true assertion gets status invalid.
- Cause: at a recursive call Eva renames the caller frame's variables (`Eval.recursion.substitution`) in the domain states. The equality domain ignores the substitution: the callee's write through `p` (which points to the renamed base of `a`) enters the modified zone under the renamed base, and `finalize_call` kills `pre` with that zone, which never intersects the caller's `a`. It is distinct from #22: `a` is a formal, never written in the caller frame, so the `Memory_zone.diff` of `leave_scope` plays no part, and fixing #22 alone (as the core does) does not remove it.
- Eliminated in `Equality_core` by `eqd_start_recursive_call` / `eqd_finalize_recursive_call` (proved sound by `eqd_finalize_recursive_call_sound` and formally contrasted with `eqd_finalize_recursive_call_upstream` by `refute_recursive_subst_finalize` and `companion_recursive_subst_finalize_both_addr_taken` in [`../../../equality-verified/rocq/NegativeWitnesses.v`](../../../equality-verified/rocq/NegativeWitnesses.v)). The adapter delegates directly to `api_eqd_start_recursive_call` and `api_eqd_finalize_recursive_call` with zero unverified recursion fallback.
- Tracked as [#181](https://github.com/Harvester57/Frama-C-verification/issues/181) (labels bug, soundness, upstream-pending); the case in `cases.json` is `181-rec-substitution`.
