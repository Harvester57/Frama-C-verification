# verified-equality: adapter notes

Adapter: [`./verified_equality.ml`](./verified_equality.ml) (`542` lines: shrunk from `783` original / `928` pre-merge Stage B lines via `EqCexp.v` and `Dropin_bridge`, retaining Stage B `HptmapVerified` weak hash-consing tables and project-scoped `State_builder` reverse/memo state). Core: `Equality_core_rocq` (extracted from [`../../../equality-verified/rocq/EqApi.v`](../../../equality-verified/rocq/EqApi.v) and [`../../../equality-verified/rocq/EqCexp.v`](../../../equality-verified/rocq/EqCexp.v)). Shared marshaling bridge: [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml). Reproducers: [`../../reproducers/equality/`](../../reproducers/equality/) ([`cases.json`](../../reproducers/equality/cases.json)).

Registered as `verified-equality` with `Eva.Domain.register_functor`, priority 9, like the native `equality` domain. It is a functor over the value abstraction because it reads the cvalue component of values (singleton checks, pointer comparability, signed zeros, origins). The domain state is directly the core's `eq_domain_state` (Patricia partition `eds_eqs`, Patricia dependency map `eds_deps`, modified zone `eds_modified`, and derived reverse base-to-expressions index `eds_rev`).

## (a) Conversions, and what is computed by the core

### Computed by the core (`Equality_core_rocq`)

| Eva / adapter responsibility | Core function | Notes |
| :--- | :--- | :--- |
| `top`, `empty`, empty-dep pruning | `api_eqd_top`, `api_eqd_empty` (with `Zone_hc`-interned modified zones), `api_eqd_prune_empty_deps` | Lattice laws and concretization soundness proved in Rocq (`0` `Admitted`, `0` custom axioms) |
| `is_included`, `join`, `widen`, `narrow` | `api_eqd_is_included_hc`, `api_eqd_join_hc`, `api_eqd_widen_hc`, `api_eqd_narrow_hc` | Parametric `HptmapVerified` `*_hc` operations with unconditional verified `( == )` short-circuits (`wf_hc_hooks`) |
| C-expression & lvalue key canonicalization, `#117` bit-exact IEEE-754 float keying (`ECConstF32`/`ECConstF64`), `#21` `AddrOf`/`StartOf` bit-offset address translation and recursive dependency extraction | `api_eq_encode_cexp`, `api_eq_encode_clval`, `api_eq_register_deps_hc` (`EqCexp.v`) | Proved sound in Rocq (`api_eq_encode_cexp_sound`, `eq_encode_float_signed_zero_distinct`, `eq_encode_cexp_deps_complete`, `eq_register_deps_hc_wf`, `bridge_encode_compcert_signed_zero_distinct`) |
| Scope sentinels (offset `-1` per variable base) | `api_eq_sentinel`, `api_eq_zone_of_vars` (`EqCexp.v`) | Proved disjoint from non-negative write bit offsets (`eq_sentinel_disjoint_nonneg`) |
| Kills, assignments, equality assumptions, equivalent lookup | `api_eqd_kill_zone_hc`, `api_eqd_assign_hc`, `api_eqd_assume_eq_hc`, `api_eqd_find_equivalents`, `api_eqs_find` | Indexed `O(|affected| log N)` kills via `eds_rev`; all partition, volatility, type, and signed-zero guards checked in Rocq |
| Scope & call/recursion lifecycle (`#22`, `#181`), Mem_exec `relate` | `api_eqd_enter_scope_hc`, `api_eqd_leave_scope_hc`, `api_eqd_start_call_hc`, `api_eqd_finalize_call_hc`, `api_eqd_start_recursive_call_hc`, `api_eqd_finalize_recursive_call_hc`, `api_eqd_relate` | `z_revert_subst` in `api_eqd_finalize_recursive_call_hc` fixes `#181`; `CallISFormals` starts from `empty_state` so Mem_exec keys stay canonical |
| Bit-exact expression equality & Patricia hash-consing hooks | `api_sym_expr_eqb`, `api_zone_eqb`, `api_mk_eq_hc_hooks` | Unconditional verified `( == )` `fast_eq`/`val_eq` callbacks (`wf_hc_hooks`) |

### Thin adapter & shared bridge TCB

- **Shared marshaling ([`../common/dropin_bridge.ml`](../common/dropin_bridge.ml)):** `zone_to_core` (with round-trip containment guard, tested on 1,211 live Frama-C 35.0~~dev cases in [`../test_dropin_bridge.ml`](../test_dropin_bridge.ml), memoized per `Memory_zone.t` via project-scoped `ZoneMemo` built with `Make_project_ephemeron_cache` and interned in `Zone_hc`), `float_to_bits`, `incompatible_signed_zeros`, `write_zone_of_ploc`, and hashing/comparison combinators.
- **Thin AST projection (`proj_cexp`, `proj_clval`, `proj_off`):** maps `Eva_ast` expressions/lvalues into `C.eq_cexp` / `C.eq_clval` (passing `_Bool -> TyInt (1, false)`, rejecting bitfields/`long double`/`CTopInt`) and hands them to `C.api_eq_encode_cexp` / `C.api_eq_encode_clval` + `C.api_eq_register_deps_hc`. Does not use native `Hcexprs`.
- **Weak hash-consing & O(1) Datatype (`Make_hc`, `Sym_hc`, `Zone_hc`, `Make_ptree_hc`, `Eqs_hc`, `Dep_hc`, `Rev_hc`, `equal_state`, `cmp_state`, `hash_state`, `rehash_state`):** `HptmapVerified` Patricia nodes (`eds_eqs`, `eds_deps`, `eds_rev`) and pure Zarith-only leaves (`sym_expr`, `zone`) are hash-consed via `Weak.Make` with lazy `Ephemeron.K1` unique integer tags and allocation-free O(1) `node_hash`. `equal_state`, `cmp_state`, and `hash_state` operate in O(1) directly on the canonical tags of `(eds_eqs, eds_deps, eds_modified)`, deliberately ignoring the derived `eds_rev` index so harmless stale index entries never affect Datatype consistency. `Sym_hc` compares IEEE-754 float bit patterns via `api_sym_expr_eqb`, strictly keeping `-0.0 <> +0.0` (`#117`). `Internal` sets `copy = Datatype.identity` and `rehash = rehash_state` (bottom-up `intern_rec` across `eds_eqs`, `eds_deps`, `eds_modified`, and `eds_rev`) so `Project.copy` and `Project.save`/`Project.load` preserve canonical sharing (verified in [`../test_multiproject.ml`](../test_multiproject.ml)).
- **Project-scoped reverse expression table (`Reverse_tbl`):** `State_builder.Hashtbl (Sym_key.Hashtbl) (Eva_exp_data)` with `dependencies = [ Ast.self ]` and `Ast.add_monotonic_state` maps each `sym_expr` key (keyed structurally by `hash_sym` / `sym_fast_eq` with `rehash = Datatype.identity`) back to the first `Eva_ast.exp` translated to it, preventing cross-project leakage in `coop_eval`/`reduce_further` and preserving reverse bindings across `Project.copy`/`Project.save`/`Project.load`.
- **Eva-side preconditions & `#198` alarms:** keeps native valuation checks (aggregate destination, indeterminate copy, volatile accesses, singleton heuristic, `Cvalue_forward.are_comparable`) and returns `Alarmset.all` in `coop_eval`, `extract_expr`, and `extract_lval` (`#198`, proved in `eva-glue-verified`, theorem `fixed_eq_coop_eval_preserves_alarms`).
- **Fast path:** unconditional physical equality `( == )` is passed to `api_mk_eq_hc_hooks` as the verified `fast_eq` / `val_eq` callbacks and to `api_eqd_{join,widen,narrow}_fast_hc` and `api_eqd_{enter,leave}_scope_fast_hc`, which return the first state when the two are physically equal (theorems `api_eqd_*_fast_*` in `EqApi.v`); `is_included` keeps an `a == b` short-circuit (see (d)). Zero `Obj.magic`, zero `assert false`.

## (b) Live Defects Eliminated

Replayed against Frama-C 35.0~~dev (`14/14` cases pass, `0` control regressions, `0` crashes):

- **[#21](https://github.com/Harvester57/Frama-C-verification/issues/21)** (`21_addr_index.c`, `21_addr_field.c`, `21_startof.c`, control `21_control_addr.c`): `AddrOf`/`StartOf` bit-offset address keys and recursive dependency extraction proved complete in `EqCexp.v`.
- **[#22](https://github.com/Harvester57/Frama-C-verification/issues/22)** (`22_rec_unscope.c`, control `22_control_rec.c`): monotonic `eds_modified` across `api_eqd_leave_scope_hc`.
- **[#181](https://github.com/Harvester57/Frama-C-verification/issues/181)** (`new_rec_substitution.c`): `api_eqd_finalize_recursive_call_hc` reverts renamed copy bases via `z_revert_subst`.
- **[#117](https://github.com/Harvester57/Frama-C-verification/issues/117)** (`117_signed_zero.c`, control `117_control_same_zero.c`): IEEE-754 bit-pattern keying in `api_eq_encode_cexp` and `Sym_hc` separates `+0.0` from `-0.0` (bridged to CompCert `Floats.Float.to_bits`).
- **[#198](https://github.com/Harvester57/Frama-C-verification/issues/198)** (`198_eq_free.c`, `198_eq_scope.c`, controls `198_control_eq_free.c`, `198_control_eq_scope.c`): `Alarmset.all` in `coop_eval` preserves cvalue's `!\dangling` and `\initialized` alarms.
- **[#23](https://github.com/Harvester57/Frama-C-verification/issues/23)** (`23_union_concat.c`): canonical transitive closure in `api_eqs_union_hc`.

## (c) Documented Sound Precision Losses

- Caller locals across a recursive call (`formals`/`none` modes) are invalidated conservatively when the callee modifies them (price of fixing `#22` and `#181`).
- Native `replace` on `Modified` kills is not modelled (terms depending on written lvalues are dropped).
- Expressions with `&&`, `||`, pointer differences, `long double`, bitfields, character constants, or `CTopInt` are untranslated (soundly ignored).

## (d) Results not computed by the core

The wiring audit (`tools/ledger/wiring_audit.ml`) follows every result of a value of the adapter back to a call of the extracted core, through named converters. The values below have at least one result that it does not follow to the core; each is listed with what that result is.

- `hash_sym`, `equal` (equality of a hash-consing table), `pretty_state`, `show_expr`: hash, table equality and printers.
- `zone_of_uncached`, `encode_exp`, `encode_lval`, `formals_of`: input builders from Eva's zones, expressions and call arguments; an expression the core cannot encode gives `None`.
- `coop_eval`, `extract_expr`, `extract_lval`, `reduce_further`: queries; with an empty partition or an expression the core cannot encode they return top or no reduction.
- `assume`: only equality and disequality conditions on comparable, non-volatile scalars reach the core; any other condition leaves the state unchanged.
- `start_call`: a callee whose initial state mode is `CallISEmpty` starts from the empty state.
- The core's concretisation says nothing about bases with a negative id; the adapter passes `Base.id` (see [`../../../equality-verified/TCB_AUDIT.md`](../../../equality-verified/TCB_AUDIT.md)).
- `is_included` answers true without calling the core when the two states are equal (`a == b`): inclusion is reflexive.
- The equality callbacks the adapter passes to the core (`( == )` in the hash-consing hooks and in the `*_fast` operations) are assumed to imply structural equality at run time; the theorems of the `*_fast` operations take `forall a b, eq a b = true -> a = b` as a premise.
