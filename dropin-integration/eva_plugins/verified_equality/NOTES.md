# verified-equality: adapter notes

Adapter: [`./verified_equality.ml`](./verified_equality.ml). Core: `Equality_core_rocq` (extracted from [`../../../equality-verified/rocq/EqApi.v`](../../../equality-verified/rocq/EqApi.v)). Reproducers: [`../../reproducers/equality/`](../../reproducers/equality/) ([`cases.json`](../../reproducers/equality/cases.json)).

Registered as `verified-equality` with `Eva.Domain.register_functor`, priority 9, like the native `equality` domain. It is a functor over the value abstraction, as the native one, because it reads the cvalue component of values (singleton checks, pointer comparability, signed zeros, origins). The domain state is the core's `eq_domain_state` (partition `eds_eqs`, dependency map `eds_deps`, modified zone `eds_modified`).

Line numbers below refer to `verified_equality.ml` as committed with these notes.

## (a) Conversions, and what is not computed by the core

### Computed by the core

| Eva operation | Core function | Adapter line |
| :--- | :--- | ---: |
| `top`, `empty` | `api_eqd_top`, `api_eqd_empty` | 441, 727 |
| `is_included`, `join`, `widen`, `narrow` | `api_eqd_is_included`, `api_eqd_join`, `api_eqd_widen`, `api_eqd_narrow` | 442-445 |
| kills (`assign` destination, `logic_assign`, Mem_exec `overwrite`) | `api_eqd_kill_zone KModified` (inside `api_eqd_assign` for assignments) | 617, 720, 739 |
| `assign` (guard on dependencies of the right expression and of the address of the left lvalue, union) | `api_eqd_assign` | 617-643 |
| `assume` on `e1 == e2` / `!(e1 != e2)` (volatile, scalar type and signed-zero guards, union) | `api_eqd_assume_eq` | 665-690 |
| registration of memory footprints | `api_dep_add`, `api_state_make` | 488-508 |
| equivalents of an expression (`extract_expr`, `extract_lval`, `reduce_further`) | `api_eqd_find_equivalents` | 524-560 |
| `show_expr` | `api_eqs_find` | 712 |
| `enter_scope`, `leave_scope` | `api_eqd_enter_scope`, `api_eqd_leave_scope` (`KDeleted`, the modified zone is kept) | 724-725 |
| `start_call` (non-recursive; modes `all` / `formals` / `none`) | `api_eqd_start_call` with the formal/actual pairs | 692-707 |
| `start_call` (recursive) | `api_eqd_leave_scope` of the substituted and withdrawn variables, as the native `start_recursive_call` (no formals binding) | 694-699 |
| `finalize_call` (recursive or not) | `api_eqd_finalize_call` (concat for `formals`/`none`) | 709 |
| comparison of expression keys | `api_sym_expr_cmp` / `api_sym_expr_eqb` (proved total order, `sym_expr_cmp_eq`, `sym_expr_eqb_eq`) | 88, 146-150 |

### Conversions (adapter TCB)

- **Zones** (`zone_of`, 200-211): `Memory_zone.Top (Top, _)` -> `ZTop (BSTop, 0)`; `Top (Set s, _)` -> `ZTop (BSFin sorted ids, 0)`; `Map` -> one `ZMap [(base id, itvs)]` per base, merged with the core's `z_join` so the result is well formed. Intervals (`itvs_of`, 194) are inclusive bit ranges folded with the core's `insert_itv`; `Int_Intervals` top -> `IItvTop`. Origins are not modelled (0). Base ids come from `Dropin_glue.zid` (`Base.id`).
- **Types** (`ity`, `sty_opt`, 232-249): integer kinds -> `TyInt (bits, signed)`, except `_Bool` -> `TyInt (1, false)` (so that `(_Bool)x` and `(unsigned char)x` are different keys); `float` / `double` -> `TyFloat false/true`; pointers -> `TyPtr`. `long double`, `_Float32`/`_Float64`, aggregates and types carrying the bitfield attribute are not translated.
- **Expressions** (`tr_exp` and friends, 311-410). The adapter does not use the native `Hcexprs` at all (no `HCE`, no `HCESet`, no `syntactic_lvalues`, no `replace`, no `HCEToZone`/`BaseToHCESet`). Each Eva expression is translated to the core's `sym_expr`:
  - constants: `CInt64` -> `EConstInt (z, bits, signed)`; `CReal (f, FDouble|FFloat)` -> `EConstFloat (Int64.bits_of_float f, is_double)`, i.e. the IEEE-754 bit pattern, so `-0.` and `+0.` (and NaN payloads) are different keys (fix of #117); `CEnum` -> its constant; `CTopInt` (unknown integer), `CChr`, long-double constants are not translated;
  - unary and binary arithmetic, comparisons, bitwise operators and casts map one to one to `EUnOp`, `EBinOp`, `ECast` with the result type; `LAnd`, `LOr`, `MinusPP`, `SizeOfArray` are not translated;
  - a plain scalar variable `x` -> `ELVar (id x, ty, volatile)`; every other scalar lvalue -> `ELMem (address, ty, volatile)`;
  - addresses are explicit bit-level arithmetic over a 0-bit integer type `aty` (227) that no C type maps to: base `&x` -> `ECast (TyPtr, ELVar (id x, aty, false))` (a marker key, never a C expression), `Field f` adds `fieldBitsOffset f`, `Index i` adds `i * bitsSizeOf elt`, `PlusPI`/`MinusPI` add or subtract `i * bitsSizeOf pointee`, `AddrOf`/`StartOf` give the address, cast to `TyPtr` (`as_ptr`, 274) so it has the type of the pointer it is assigned to. The key of an address therefore contains every lvalue the address depends on (index variables, pointers): this is what makes the core kill `&a[i]`, `&ptr->y` and `m[i]` when `i` or `ptr` is written (fix of #21). Bitfield lvalues are not translated.
  - The property the adapter relies on (not proved): two Eva expressions with the same key have the same concrete value. It holds for the translation above because constants are bit-exact, lvalue keys carry the scalar type that determines how the cell is read, and addresses are computed in bits (two lvalues with the same key have the same address and read type). Distinct keys with equal values (for instance `&a[i]` and `a + i`) only lose precision.
- **Dependency footprints** (`lval_zone`, `register_deps`, 478-508), as the native `add_one_dep`: a plain variable -> `Locations.zone_of_varinfo`; any other read lvalue -> `Eva_ast.PreciseDepsOf.zone_of_exp` of the lvalue in the current valuation. All read lvalues of a translated expression are registered (the native domain registers only the outermost lvalues, but the core's `expr_deps` recomputes the footprint of an expression from the footprints of its lvalue nodes). The base marker of a variable whose address is taken gets the first bit of that variable as footprint: the address is constant, so any zone is sound; this one makes scope exit (whole variable, `KDeleted`) remove addresses of a dead local, as the native domain does, while writes to other parts of the variable keep them.
- **Reverse table** (`reverse`, 152): the core stores keys only; to evaluate a class member with the oracle, the adapter keeps, for each key, the first Eva expression translated to it. It replaces `HCE.to_exp`. A member without an entry is skipped (no reduction).
- **Datatype** (90-140): `compare`, `equal`, `hash` are structural over the core state (classes, dependency map, zone), using the core's `sym_expr_cmp`; the core keeps classes, partitions and dependency maps sorted, so no further canonicalization is needed, and equal states hash equally.
- **Option** `-eva-equality-through-calls` / `-eva-equality-through-calls-function` read as in the native domain (`call_init_state`, 417); an unknown value (native `assert false`) is read as `formals`.

### Not computed by the core (native Eva logic kept, or sound fallback)

| Place | Choice | Line |
| :--- | :--- | ---: |
| Eva-side preconditions of `assign`: aggregate destination, indeterminate copy (uninitialized or escaping), volatile accesses in the valuation, singleton value at a singleton location | native checks kept (the last one is a native precision/performance heuristic); on failure the core still kills the written zone | 617-633 |
| Eva-side preconditions of `assume`: pointer comparability (`Cvalue_forward.are_comparable`), volatile accesses, scalar type, singleton cases | native checks kept; the signed-zero fact `not (incompatible_zeros ...)` is computed from cvalue and passed to the core as `no_signed_zero_conflict` (the core decides whether it matters, for float types) | 579-588, 665-690 |
| expression translation and constant folding | `Eva_ast.const_fold` (native) before translation, as the native domain; untranslatable expressions -> no equality (sound) | 397-410 |
| footprints | `Eva_ast.PreciseDepsOf.zone_of_exp`, `Locations.zone_of_varinfo`, `Locations.enumerate_valid_bits Write`, `Memory_zone.of_bases` (native) | 478-486, 617, 720, 739 |
| `coop_eval`: narrowing of the oracle results, `imprecise_origin`, alarms | native code; returns `Alarmset.none` when at least one equivalent was evaluated (native behaviour), `Alarmset.all` and top otherwise (stricter than native when no equivalent has an Eva expression) | 510-537 |
| `reduce_further` | uses `Eva_ast.Exp.equal` (OCaml float `=`) only to skip the queried expression itself; skipping an equivalent is sound | 550-560 |
| `relate` (Mem_exec) | not modelled by the core: `empty` for a state without equality, `top` otherwise (sound, disables the cache for such states; native computes it from its `Deps`) | 735-737 |
| `filter`, `reuse`, `project` (Mem_exec) | `Domain_builder.Complete` defaults (identity, `previous_output`, top), as the native domain | 448 |
| `update`, `initialize_variable`, `initialize_variable_using_type`, `backward_location`, `evaluate_predicate`, `reduce_by_predicate`, ACSL extensions, loops | identity / `Complete` defaults, as the native domain (no ACSL predicate is modelled by the core) | 589, 728-729 |
| native `replace` on `Modified` kills (substituting an equivalent lvalue for the written one inside terms) | not modelled by the core: such terms are removed (precision only) | - |
| `eqd_is_included` | the core compares partitions and modified zones, not dependency maps (native also checks `Deps.is_included`); probed with a loop whose pointer target set grows while an equality on `*p` persists: same statuses as native and cvalue (all Unknown, no wrong status). Recorded as a residual gap of the core's lattice, see (d) | 442 |

Fast path: `DROPIN_FAST_PATH=1` enables only `a == b` short-circuits in `join` and `is_included` (442-443). No other physical equality, no `Obj.magic`, no `assert false`.

## (b) Defect locus and live results

All runs: `frama-c -no-unicode -load-module dropin_common.cmxs,verified_equality.cmxs file.c -eva -eva-domains cvalue,<D> <args> -then -report-csv`, Frama-C 34.0~beta, replayed with `plugin_bench.py replay` (9/9 cases meet their expectations on both sides). Every program was also run concretely (gcc -O0, clang -O2, clang ASan+UBSan: identical output, no report).

| Issue | Case | Defect locus | Native | Verified | cvalue only |
| :--- | :--- | :--- | :--- | :--- | :--- |
| #21 | `21_addr_index.c` (line 21) | `equality.ml:248-252` + `hcexprs.ml:64-67,136-137`: native kill of `AddrOf`/`StartOf` terms. Replaced: kills are the core's `eqs_kill_zone` over `expr_deps`, and address keys contain their index/pointer lvalues | Invalid or unreachable (bottom without alarm) | Unknown | Unknown |
| #21 | `21_addr_field.c` (line 21) | same | Dead (bottom) | Valid | Valid |
| #21 | `21_startof.c` (line 20) | same | Invalid or unreachable (bottom) | Unknown | Unknown |
| #21 control | `21_control_addr.c` (lines 20, 23) | classes `{t, a[i]}` and `{p, q, &a[i]}` with `i` unchanged | Valid, Valid | Valid, Valid | Unknown, Unknown |
| #22 | `22_rec_unscope.c` (line 25), `-eva-unroll-recursive-calls 2` | `equality_domain.ml:261-265,282-288,501-515` (`Memory_zone.diff` of the modified zone at scope exit). Replaced: scope exit is the core's `eqd_leave_scope` (modified zone kept), call exit the core's `eqd_finalize_call` | Dead (bottom) | Valid | Valid |
| #22 control | `22_control_rec.c` (line 33), same option | class `{g1, g2}` restored by `finalize_call` after recursive calls | Valid | Valid | Unknown |
| #23 | `23_union_concat.c` (line 36), role `not-reproduced` | `equality.ml:320-330` (`Equality.Set.union`, reached by `concat` in `finalize_call` and by `narrow`). Replaced in the adapter by the core's `eqs_union` (inside `eqd_concat` / `eqd_narrow`) | Valid | Valid | Unknown |
| #117 | `117_signed_zero.c` (line 24), `-warn-special-float none` | `hcexprs.ml:24-56,74-90` with `eva_ast_types.ml` derived float `=`. Replaced: the adapter does not hash-cons Eva expressions; keys are core `sym_expr` with bit-pattern float constants | Invalid or unreachable | Unknown | Unknown |
| #117 control | `117_control_same_zero.c` (line 24), same option | same `-0.` constant: one key, class `{w, t, a * -0.}` | Valid | Valid | Unknown |

- #21, #22 and #117 are eliminated in live Eva: the verified runs reach the assertion with a sound status, the native runs reach bottom or a false Invalid on concretely true assertions. Each has a control where the verified domain proves what only an equality domain proves (cvalue alone gives Unknown) and agrees with native.
- #22 was also checked with `-eva-equality-through-calls none` (native Dead, verified Valid) and `all` (both Valid, as documented in the issue).
- #23 does not reproduce in whole-program Eva on this image: the program builds, after the call, exactly the caller/callee classes of the deterministic Part D reproducer, and the native `Equality.Set.union` merges them correctly (dumped with `-eva-msg-key d-equality`: `{g2 = g3 = g0 = g4 = g2 + g3 = g3 + g4 = g0 + g1}`), with `formals` and with `none`. The corruption depends on the iteration order of hash-consed terms, which the analysis of a real program did not hit; it stays a library-level defect (Part D of `equality-verified/diff`). The case is kept with the observed statuses; the verified domain proves the assertion too (the merged class is needed: cvalue alone is Unknown).
- #117 and the Inout_sign_core Hcexprs model. The owner preferred keying equalities on `Inout_sign_core_rocq`'s verified Hcexprs model (`HcexprsSpec.v`, `exp_eqb_fixed`, `hashcons_fixed`). It was evaluated and not used, because it does not fit the Equality core: the core's state is keyed on its own `sym_expr`, so a second expression model would need an unproved translation between the two; and the Hcexprs model has no scalar types, no volatility, no struct fields, a single float format and collapses most binary operators into `BOtherOp` tags, so it cannot by itself tell apart expressions whose values differ (for instance `(int)x` and `(unsigned)x`, or `s.f` and `s.g`). The property that fixes #117, comparison of floating-point constants by bit pattern, is provided by the Equality core's own `sym_expr_cmp` on `EConstFloat` (proved `sym_expr_cmp_eq`: `Eq` iff structurally equal, with bits as `Z`), which is the comparison used for every class, dependency map and lookup of the domain. What remains native around expressions: `Eva_ast.const_fold` (it builds the `-0.`/`+0.` constants correctly; the defect was in their comparison), the translation itself (adapter TCB), `Eva_ast.Exp.equal` in `reduce_further` (only to skip the queried expression, sound), and the reverse table standing in for `HCE.to_exp`. None of `hcexprs.ml` is used.

## (c) Precision versus native

On the reproducers the verified domain is as precise as native on every control. On a small mixed program (struct fields, array element with a write to another element, pointer dereference, integer cast, float equality, loop, recursion; three call modes) the verified domain proves the same assertions as native except one:

- Caller locals across a recursive call (`formals`/`none` modes): `x = v ? 1 : 2; y = x; f(n - 1, ...); if (x == 1) assert y == 1;` inside the recursive `f`. Native proves it, verified gives Unknown (cvalue Unknown). Native keeps `x == y` only because of the #22 mechanism: its `leave_scope` subtracts the callee frame's `x`, `y` (same varinfos, the domain does not apply the recursion substitution) from the modified zone, which is exactly what makes `22_rec_unscope.c` unsound when the callee does write the caller's `x` through a pointer. The core keeps the modified zone monotone, so the caller's `x == y` is killed by `concat`; this is the price of the fix.
- Native `replace` keeps terms such as `g2 + g3` after a write to `g3` by rewriting them to `g2 + g2` when `g2 == g3`; the verified domain drops them.
- Writes to an array element kill addresses of other elements only when the written bits cover bit 0 of the array (the base marker footprint); element read keys (`a[i]`) depend on their cell and index only, as in native.
- Mem_exec: `relate` returns top on states with equalities, so the cache is not used for calls made in such states (performance only).

## (d) Candidate new Frama-C defects

None found. Two probes of differences between native and verified (a dangling local address kept in a global across calls; a loop whose pointer target set grows while an equality on `*p` persists) gave identical statuses for native, verified and cvalue. Residual, not a Frama-C defect: the core's `eqd_is_included` does not compare dependency maps (native `Deps.is_included` does); no wrong status was observed, the Eva product's inclusion test also requires cvalue inclusion, which in these probes changes whenever the footprints grow.
