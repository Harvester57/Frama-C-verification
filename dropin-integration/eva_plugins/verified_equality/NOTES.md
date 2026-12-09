# verified-equality: adapter notes

Adapter: [`./verified_equality.ml`](./verified_equality.ml) (`327` lines, shrunk from `783` lines). Core: `Equality_core_rocq` (extracted from [`../../../equality-verified/rocq/EqApi.v`](../../../equality-verified/rocq/EqApi.v) and [`../../../equality-verified/rocq/EqCexp.v`](../../../equality-verified/rocq/EqCexp.v)). Shared marshaling bridge: [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml). Reproducers: [`../../reproducers/equality/`](../../reproducers/equality/) ([`cases.json`](../../reproducers/equality/cases.json)).

Registered as `verified-equality` with `Eva.Domain.register_functor`, priority 9, like the native `equality` domain. The domain state is directly the core's `eq_domain_state` (`eds_eqs`, `eds_deps`, `eds_modified`).

## (a) Conversions, and what is computed by the core

### Computed by the core (`Equality_core_rocq`)

| Eva / adapter responsibility | Core function | Notes |
| :--- | :--- | :--- |
| `top`, `empty`, `is_included`, `join`, `widen`, `narrow` | `api_eqd_top`, `api_eqd_empty`, `api_eqd_is_included`, `api_eqd_join`, `api_eqd_widen`, `api_eqd_narrow` | Lattice laws and concretization soundness proved in Rocq (`0` `Admitted`, `0` custom axioms) |
| C-expression & lvalue key canonicalization, `#117` bit-exact IEEE-754 float keying (`ECConstF32`/`ECConstF64`), `#21` `AddrOf`/`StartOf` bit-offset address translation and recursive dependency extraction | `api_eq_encode_cexp`, `api_eq_encode_clval`, `api_eq_register_deps` (`EqCexp.v`) | Proved sound in Rocq (`api_eq_encode_cexp_sound`, `eq_encode_float_signed_zero_distinct`, `eq_encode_cexp_deps_complete`, `bridge_encode_compcert_signed_zero_distinct`) |
| Scope sentinels (offset `-1` per variable base) | `api_eq_sentinel`, `api_eq_zone_of_vars` (`EqCexp.v`) | Proved disjoint from non-negative write bit offsets (`eq_sentinel_disjoint_nonneg`) |
| Kills, assignments, equality assumptions, equivalent lookup | `api_eqd_kill_zone`, `api_eqd_assign`, `api_eqd_assume_eq`, `api_eqd_find_equivalents`, `api_eqs_find` | All partition, volatility, type, and signed-zero guards checked in Rocq |
| Scope & call/recursion lifecycle (`#22`, `#181`), Mem_exec `relate` | `api_eqd_enter_scope`, `api_eqd_leave_scope`, `api_eqd_start_call`, `api_eqd_finalize_call`, `api_eqd_start_recursive_call`, `api_eqd_finalize_recursive_call`, `api_eqd_relate` | `z_revert_subst` in `api_eqd_finalize_recursive_call` fixes `#181` |
| Total order on expression keys & canonical dependency bindings | `api_sym_expr_cmp`, `api_sym_expr_eqb`, `api_dep_bindings` | Canonical `FMapAVL` key-order enumeration for structural `compare`/`hash` |

### Thin adapter & shared bridge TCB

- **Shared marshaling ([`../common/dropin_bridge.ml`](../common/dropin_bridge.ml)):** `zone_to_core` (with round-trip containment guard, tested on 1,175 live Frama-C 35.0~~dev cases in [`../test_dropin_bridge.ml`](../test_dropin_bridge.ml)), `float_to_bits`, `incompatible_signed_zeros`, `write_zone_of_ploc`, and structural comparison/hashing combinators.
- **Thin AST projection (`proj_cexp`, `proj_clval`, `proj_off`):** maps `Eva_ast` expressions/lvalues into `C.eq_cexp` / `C.eq_clval` (passing `_Bool -> TyInt (1, false)`, rejecting bitfields/`long double`/`CTopInt`) and hands them to `C.api_eq_encode_cexp` / `C.api_eq_encode_clval` + `C.api_eq_register_deps`. Does not use native `Hcexprs`.
- **Reverse table (`reverse`):** maps each `sym_expr` key back to the first `Eva_ast.exp` translated to it so `coop_eval` and `reduce_further` can query Eva's oracle.
- **Eva-side preconditions & `#198` alarms:** keeps native valuation checks (aggregate destination, indeterminate copy, volatile accesses, singleton heuristic, `Cvalue_forward.are_comparable`) and returns `Alarmset.all` in `coop_eval`, `extract_expr`, and `extract_lval` (`#198`, proved in `eva-glue-verified`, theorem `fixed_eq_coop_eval_preserves_alarms`).
- **Fast path:** `DROPIN_FAST_PATH=1` enables only `a == b` short-circuits in `join` and `is_included`; zero other `==`, zero `Obj.magic`, zero `assert false`.

## (b) Live Defects Eliminated

Replayed against Frama-C 35.0~~dev (`14/14` cases pass, `0` control regressions, `0` crashes):

- **[#21](https://github.com/Harvester57/Frama-C-verification/issues/21)** (`21_addr_index.c`, `21_addr_field.c`, `21_startof.c`, control `21_control_addr.c`): `AddrOf`/`StartOf` bit-offset address keys and recursive dependency extraction proved complete in `EqCexp.v`.
- **[#22](https://github.com/Harvester57/Frama-C-verification/issues/22)** (`22_rec_unscope.c`, control `22_control_rec.c`): monotonic `eds_modified` across `api_eqd_leave_scope`.
- **[#181](https://github.com/Harvester57/Frama-C-verification/issues/181)** (`new_rec_substitution.c`): `api_eqd_finalize_recursive_call` reverts renamed copy bases via `z_revert_subst`.
- **[#117](https://github.com/Harvester57/Frama-C-verification/issues/117)** (`117_signed_zero.c`, control `117_control_same_zero.c`): IEEE-754 bit-pattern keying in `api_eq_encode_cexp` separates `+0.0` from `-0.0` (bridged to CompCert `Floats.Float.to_bits`).
- **[#198](https://github.com/Harvester57/Frama-C-verification/issues/198)** (`198_eq_free.c`, `198_eq_scope.c`, controls `198_control_eq_free.c`, `198_control_eq_scope.c`): `Alarmset.all` in `coop_eval` preserves cvalue's `!\dangling` and `\initialized` alarms.
- **[#23](https://github.com/Harvester57/Frama-C-verification/issues/23)** (`23_union_concat.c`): canonical transitive closure in `api_eqs_union`.

## (c) Documented Sound Precision Losses

- Caller locals across a recursive call (`formals`/`none` modes) are invalidated conservatively when the callee modifies them (price of fixing `#22` and `#181`).
- Native `replace` on `Modified` kills is not modelled (terms depending on written lvalues are dropped).
- Expressions with `&&`, `||`, pointer differences, `long double`, bitfields, character constants, or `CTopInt` are untranslated (soundly ignored).
