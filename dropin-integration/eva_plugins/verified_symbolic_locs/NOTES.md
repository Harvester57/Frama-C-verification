# verified-symbolic-locs: adapter notes

Adapter: [`./verified_symbolic_locs.ml`](./verified_symbolic_locs.ml) (shrunk `744 -> 403` LoC, `-45.8%`). Core: Stage D `HptmapVerified`-backed `SymbolicLocs_core` + `SymLocsCexp` ([`../../../symbolic-locs-verified/rocq/extracted/symbolic_locs_core_rocq.ml`](../../../symbolic-locs-verified/rocq/extracted/symbolic_locs_core_rocq.ml), `222` audited theorems including `25` in `SymLocsCexp.v`, API in [`../../../symbolic-locs-verified/rocq/SymLocApi.v`](../../../symbolic-locs-verified/rocq/SymLocApi.v)). Reproducers: [`../../reproducers/symbolic_locs/cases.json`](../../reproducers/symbolic_locs/cases.json).

Stage D `Hptmap_core` migration (`kmap`/`bmap` canonical Patricia trees with 30-bit `sym_expr_hash` and parametric `sl_hc_hooks`) wires weak hash-consing via [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml) (`Make_ptree_hc`, `Make_weak_val`, `bijective_bid`) with O(1) `(==)` subtree sharing (`api_join_hc` + `api_is_included_hc`, 2,000 iters: `N=64` `743.8ms -> 74.3ms` `10.0x`, `N=256` `11,085.6ms -> 273.8ms` `40.5x`, `N=512` `44,920.0ms -> 542.8ms` `82.8x`). Expression/lval lowering (`api_lower_cexp_tagged`, `api_lower_clval`), bit-to-byte floor coarsening (`api_zone_of_bit_entries`), and assign/logic-assign dispatch (`api_assign_lval_hc`, `api_logic_assign_dispatch_hc`) are delegated to `SymLocsCexp.v`.

The domain is registered as `verified-symbolic-locs`, priority 9, with `Eva.Domain.register` on a functor-free `Abstract_domain.Leaf` (value `Cvalue.V.t` through `Main_values.cval`, location `Precise_locs` through `Main_locations.ploc`), as the native `symbolic-locations` (`Abstractions.Domain.register ~priority:9 (module D)`, `symbolic_locs.ml:623-629`). The state type is the core's `sl_state`.

## (a) Conversions and what is not computed by the core

Line numbers refer to `verified_symbolic_locs.ml`.

### Conversions (Frama-C to core and back)

| Item | Lines | Conversion |
| :--- | :--- | :--- |
| Bases | shared [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml) | Project-scoped bijective interning via `State_builder` (`Bij_tbl`, `Bij_rev`, `Bij_counter`, `dependencies = [ Ast.self ]`, monotonic): NULL is `0`, every other base gets a fresh positive integer within the current project, preventing cross-project collisions and preserving reverse bindings across `Project.copy`/`Project.save`/`Project.load`. `State` sets `copy = Datatype.identity` and `rehash = rehash_state` (bottom-up `intern_rec` on `sl_values`, `sl_zones`, `sl_deps`, `sl_syn`; verified in [`../test_multiproject.ml`](../test_multiproject.ml)). |
| Scalar types | 93-110 | `TInt`/`TEnum` to `TyInt (bitsSizeOfInt, isSigned)`, `_Bool` to `TyInt (1, false)` (so that a `_Bool` read and an `unsigned char` read of the same byte are different keys), `float`/`_Float32` and `double`/`_Float64` to `TyFloat`, pointers to `TyPtr`; anything else (long double, aggregates) has no scalar type and is never a key. |
| Keys (expressions and lvalues) | 128-268 | Structural, partial encoding into `sym_expr`. Encoded only when `raw_eval` agrees with C: integer constants, float constants as exact bit patterns (`Int64.bits_of_float`, and `Int32.bits_of_float` for single-precision constants after an exactness check, 123-142), scalar lvalue reads, integer unary and binary arithmetic, bitwise operations and comparisons, integer-to-integer, same-kind float and pointer-to-pointer casts, pointer plus or minus an integer. Offsets are bytes (the unit of pointer values in `Cvalue.V`): a field adds its byte offset, an index or a pointer-arithmetic operand is multiplied by the element size in 64-bit arithmetic (`scale`, 120). A variable without offset is `ELVar`, every other lvalue is `ELMem` of its address; `&v`/array decay is `EAddrOf (ELVar v)`. Not encoded (`None`): shifts, `MinusPP`, `&&`/`||`, float arithmetic, int/float/pointer conversions, casts to `_Bool`, bit-fields and fields at a non-byte offset, `CTopInt`, `CChr`, long double, `SizeOfArray`. A non-encoded expression is never recorded and a query on it answers top with all alarms. Volatility: host variable type or lvalue type volatile (258-263). |
| Values | 282-385 | `Cvalue.V.t` to `cval`: `Top` to `CVTop` (base set sorted, origin 0); `Map` to a `CVMap` sorted by base id. Per base, integer ivals (tested first, because `Ival.is_float` also holds on the integer 0) become `ISet` (sorted, at most `sc` elements) or `ITop {min; max; rem; modu}` from `Ival.min_max_r_mod`; float ivals (NULL base only) become `IFloat64`/`IFloat32` according to the C type of the key, bounds kept as OCaml floats bit for bit (single-precision bounds checked exact), NaN flag kept. Back conversion (`v_back`, 338) uses `inject_singleton`/`join`, `inject_interval`, `Fval.inject`. `cval_of_v` (373) only hands a map to the core when the round trip gives back a `V.equal` value; otherwise the value is not given to the core (the entry is dropped, an assignment only invalidates). `sc` is Frama-C's small-set cardinal `Int_set.get_small_cardinal ()` (282). |
| Zones | 392-414 | `Memory_zone.t` (bits) to the core's `zone` (bytes): each bit interval `[lo, hi]` becomes `[lo/8, hi/8]` (floor). Exact for byte-aligned zones, a sound over-approximation for bit-field zones (more intersections, so more keys killed). This is the only non-exact conversion; it is needed so that zone offsets, key offsets and pointer offsets share one unit, as the core's `loc_sound`/`gamma_zone` assume. `Top (Set s)` becomes the per-base `IItvTop` map (same set of cells), `Top Top` becomes `ZTop BSTop` (kills everything). Zones are built with `api_zone_range`, `api_zone_base`, `api_zone_join`, so they are well formed. |
| Datatype | 422-503 | `compare` on the values and zones of the state, each list sorted by the core's `api_sym_expr_cmp`; floats compared by bit pattern. The reverse indexes are ignored, as in native `Memory.compare` (they are caches, and `filter` empties them). `equal` is `compare = 0`; `hash` is the structural hash of the sorted key list (keys only hold integers, booleans and constructors), so it is consistent with `equal`. Mem_exec hashes filtered states with these functions. |
| Valuation entries | 569-608 | Mirror native `update` (`symbolic_locs.ml:478-500`): only records `Created`/`Reduced`, initialized, not escaping; the choice of interesting expressions is the core's `api_interesting_exp`, given two predicates read from the valuation through a side table of the lvalue reads met while encoding (location of the lvalue not a singleton; value of the read not a singleton). Dependency zone: Frama-C's `PreciseDepsOf.zone_of_exp` over `find_loc_def` (native: same, but `Self.fatal` on an unknown location; here the top location gives a `ZTop` zone, which the core never stores). Entries are given in valuation fold order, as native. |
| Recursion bases | 611-614 | `D` = both sides of `substitution` plus `withdrawal` plus `base_withdrawal`. |

### Operations (all computed by the core)

| Eva hook | Lines | Core call |
| :--- | :--- | :--- |
| `top`, `empty` | 628, 634 | `api_top`, `api_empty` |
| `is_included`, `join`, `widen`, `narrow` | 629-632 | `api_is_included`, `api_join sc`, `api_widen sc []`, `api_narrow`. No integer widening hints are passed (native `V.widen` gets none either). `join` and `widen` go through `api_join_hc_fast` / `api_widen_hc_fast`, which return the first state when the two are physically equal; `is_included` keeps an equality short-circuit (see (e)). |
| `extract_expr`, `extract_lval` | 636-656 | `api_extract`; found value converted back, `Alarmset.none` (as native); not found, not encodable or not convertible: top with `Alarmset.all`. |
| `update`, `assume` | 658-661 | `api_update`, `api_assume` on the entries. |
| `assign` | 663-692 | `api_assign ents k z_lv z_ind ov exact volatile scalar`, with `z_lv` = `enumerate_valid_bits Read` of the written location (as native `kill`), `z_ind` = `PreciseDepsOf.indirect_zone_of_lval`, `exact` = `Locations.cardinal_zero_or_one`, `volatile` = `valuation.is_volatile`, `scalar` = `is_scalar`, `ov` = the assigned value (or the copied value when initialized and not escaping), `None` when not convertible. When the written lvalue has no key: `api_update` then `api_store_indeterminate z_lv`. |
| `start_call`, `finalize_call` | 700-708 | `api_start_call ents (Some D or None)`, `api_finalize_call (Some D or None) post`. |
| `enter_scope`, `leave_scope` | 710-711 | `api_enter_scope`, `api_leave_scope` (native: identity, and removal by syntax only). |
| `logic_assign` | 713-726 | `Frees`: `api_free` on the bases of the freed location (`precise_loc_of_assign` gives the addresses pointed by the term); a `Top` location gives `api_top`. Other clauses: `api_logic_assign` of the location's zone. |
| `filter`, `reuse`, `overwrite` | 732-736 | `api_filter`, `api_reuse`, `api_overwrite`. |

### Not modelled by the core (sound fallback chosen)

- `relate` (731): `Base.SetLattice.empty`, as native (the domain relates no base by itself).
- `project` (735): `api_top`, as native.
- `initialize_variable`, `initialize_variable_using_type` (728-729): identity, as native (initializers are singletons; the core models no initialization).
- `evaluate_predicate`, `reduce_by_predicate`, `interpret_acsl_extension`, `backward_location`, `reduce_further`, `show_expr`, loop hooks: `Domain_builder.Complete` defaults (Unknown / no reduction), as native.
- Expressions outside the encodable fragment: not recorded, top on query (see Keys).
- Values that cannot be converted exactly (round-trip check fails, long double, more than `sc` elements in a set): the entry is dropped; an assignment of such a value only invalidates.
- Diagnostics: `SYMLOCS_DBG=1` prints the states around `assign`, `free` and calls on stderr; it never changes a state (27, 685, 694, 722).

Shared-glue note: `dropin_glue.ml` is not used. Its `zid` (`Base.id`) can give a non-positive or colliding id for the core's base sets; this adapter has its own interning (41-69). Equivalent helpers could move to the shared glue later.

## (b) Defect locus and live results

All five buggy code paths are in native `symbolic_locs.ml` code that the adapter replaces by core calls; no native code of the domain is called. Runs: `framac-analysis:latest` (Frama-C 34.0~beta), `cvalue,<domain>`, replayed with `plugin_bench.py replay` (10/10 expectations met).

| Issue | Native code replaced | Core function | Native result | Verified result |
| :--- | :--- | :--- | :--- | :--- |
| 57 Mem_exec stale replay | `Memory.filter`, `D.reuse` (`:407-414,583-586`) | `api_filter`, `api_reuse` (replays a key only when its zone and value bases are inside the call's bases) | the second `f()` is replayed (`Reusing old results for call to f` printed), lines 25 and 28 `Dead`, `NON TERMINATING FUNCTION` | the same replay happens (message printed), `r == &y` and `reach` `Valid`, 100% coverage |
| 58 Mem_exec merge crash | `K2V.merge` with `assert false` (`:59-63,425-432`) | `api_reuse` (never fails) | exit 125, `Assertion failed` at `symbolic_locs.ml:62` | exit 0, replay message printed, `r == &y` `Valid` (cvalue alone: Unknown) |
| 59 free keeps dangling keys | no `free` handling (`:215-220`) | `api_free` on `Frees` clauses (trace confirms the key `t[i] -> {&__malloc_main_l19}` is removed) | `!\dangling(&t[i])` alarm absent at line 25 | alarm present (`Unknown`) at line 25, as with cvalue alone |
| 60 finalize ignores recursion | `D.finalize_call` (`:547`) | `api_finalize_call (Some D)` (trace: `*g -> {7}` removed at the return) | lines 30 and 32 `Dead` | `res == 9` and `reach` `Valid` |
| 61 start_call removes by syntax | `start_recursive_call`, `remove_variables` (`:343-349,538-545`) | `api_start_call ents (Some D)` (trace: `*p -> {5}` removed at the recursive call) | `res == 7` `Invalid or unreachable` | `res == 7` `Unknown` (cvalue alone: Unknown) |

All five issues are eliminated in live Eva. Controls (`ctl_memexec_int.c`, `ctl_free_kept.c`, `ctl_recursion_global.c`) are proved `Valid` by both domains and are Unknown with cvalue alone, so the verified domain still tracks the symbolic locations those properties need, across a Mem_exec replay, a `free` and recursive calls.

Note on #59: the reproducer is not UB-free. The defect is a missing alarm; that alarm is only a true alarm in the executions with `nd != 0`, which read a dangling pointer. The `nd == 0` execution is defined. The case uses the runner's `"absent"` status for the native side.

## (c) Precision differences versus native

Small probe (`t[i]`, `a[j]`, `d[i]` double, `s[i].g`, `a[j] + a[i]`, a loop, two Mem_exec-replayed calls), cvalue / native / verified:

- Equal on int array cells, double array cells, struct fields of array elements, binary expressions of two imprecise reads (all `Valid` with both domains, `Unknown` with cvalue alone), and on the loop (`Unknown` for all three).
- Verified less precise on a pointer-valued key across a Mem_exec replay: `t[i] = &x; f(); f(); r = t[i]; assert r == &x;` with `f` writing `x` is `Valid` natively and `Unknown` with the verified domain. The key's value mentions `x`, a base of the call: `api_reuse` removes it from the current input (`sl_remove_bases`) and does not replay it from the cached output because its zone (`t`, `i`) is outside the call's bases. Native replays it (correct here, but the same mechanism is issue 57).
- Verified less precise on any key created inside a replayed callee: `void f(void) { t[i] = 5; }` called as `f(); t[0] = 0; t[1] = 0; f();` (the second call is replayed), then `r = t[i]; assert r == 5;` is `Valid` natively and `Unknown` with the verified domain. The key's zone (`t`, `i`) is inside the call's bases, but the core's `aval_within` checks every base of the value, and `aval_base_list` (`map fst m`) includes the NULL base `0` of an integer value, which is never in the call's bases. So the verified `sl_reuse` never replays a key whose value is (or contains) a number. This is a precision limit of the core (`SymLocDomain.v`, `aval_within`), not of the adapter; it is sound.
- `free` of a possibly-NULL pointer does not drop unrelated integer keys (`a[j] -> {7}` survives `free(p)` with `p` in `{NULL; &__malloc}`): the freed location reaching `logic_assign` holds only the allocated base.
- `DROPIN_FAST_PATH=1` gives the same 10/10 replay results.
- Expected but not observed on the reproducers: keys using shifts, pointer difference, float arithmetic or int/float conversions are never recorded by the verified domain (outside the encodable fragment), and bit-field zones are rounded to bytes (extra kills).

## (d) Candidate new Frama-C defects

None found. Side observation on the shared runner (not Frama-C): its crash markers did not match Frama-C 34's `Unexpected error ... Assertion failed` output; reported to the coordinator, who fixed `plugin_bench.py`.

## (e) Results not computed by the core

The wiring audit (`tools/ledger/wiring_audit.ml`) follows every result of a value of the adapter back to a call of the extracted core, through named converters. The values below have at least one result that it does not follow to the core; each is listed with what that result is.

- `hash_klist`, `hash_bkt`: hash functions of the hash-consing tables.
- `entries`: builds the core's `val_entry` list from Eva's valuation.
- `is_included` answers true without calling the core when the two states are equal (`equal_state a b`): inclusion is reflexive.
- The equality callbacks the adapter passes to the core (`( == )` in the hash-consing hooks and in the `*_fast` operations) are assumed to imply structural equality at run time; the theorems of the `*_fast` operations take `forall a b, eq a b = true -> a = b` as a premise.
