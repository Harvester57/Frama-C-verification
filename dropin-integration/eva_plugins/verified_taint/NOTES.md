# verified-taint: adapter notes

Adapter: [`./verified_taint.ml`](./verified_taint.ml), registered as `verified-taint` (priority 6, same as native `taint`), over the extracted `Taint_core` ([`../../../taint-verified/rocq/extracted/taint_core_rocq.mli`](../../../taint-verified/rocq/extracted/taint_core_rocq.mli), API in [`../../../taint-verified/rocq/TaintApi.v`](../../../taint-verified/rocq/TaintApi.v)). Reproducers: [`../../reproducers/taint/cases.json`](../../reproducers/taint/cases.json).

All results below were observed on `framac-analysis:latest` (Frama-C 34.0~beta), with `-eva -eva-domains cvalue,taint` (native) and `-eva -eva-domains cvalue,verified-taint` (verified). All 62 expectations of `cases.json` (31 cases: 13 defect, 18 control, 0 not-reproduced; each checked native and verified) match, with and without `DROPIN_FAST_PATH=1`.

## (a) Conversions and places where Eva logic is not computed by the core

The domain state is the core's `multi_taint_state`. Every lattice operation calls the core: `top`, `join`, `widen`, `narrow` and `is_included` are `api_mt_*` (lines 665-669). The transfer functions call the core too: `assign`, `assume`, `start_call` and `finalize_call` are `api_mt_assign`, `api_mt_assume`, `api_mt_start_call` and `api_mt_finalize_call` (lines 679-747). So do `enter_scope`/`leave_scope` (`api_mt_enter_scope`, `api_mt_leave_scope`, lines 792-805), `logic_assign` (`api_mt_logic_assign`, line 761) and the Mem_exec operations `relate`/`filter`/`project`/`reuse`/`overwrite` (`api_mt_relate`, `api_mt_filter`, `api_mt_reuse`, lines 812-829). The ACSL side calls the core as well: taint/untaint is `api_mt_acsl_taint`/`api_mt_acsl_untaint` and the `\tainted*` queries are `api_mt_taint_names_by_kind` (lines 916-1004). Like native, the domain infers no values: `extract_expr`/`extract_lval` return `Cvalue.V.top`.

### Conversions (adapter only)

- **Taint namespaces (lines 44-73).** Strings are interned to non-negative integers. `default`, `private` and `public` are pinned to 0, 1 and 2, as hard-wired in the core (`ns_default`, `ns_private`, `ns_public`); other names count from 3.
- **Zones (lines 81-117).** A `Memory_zone.t` becomes the core's `zone`. Each base is identified by `Base.id`, through `Dropin_glue.zid`. Its bit intervals are rebuilt with the core's `insert_itv`, which yields the sorted, non-adjacent lists required by `wf_itvs`. The zone itself is built with `api_z_add`, which keeps base keys sorted. `Memory_zone.Top(Top, _)` maps to `api_z_top`.
  - A zone the conversion cannot represent exactly is approximated in the sound direction: a garbled zone over a finite base set, a negative base id, or `Int_Intervals` top. Such a zone becomes `api_z_top` when it is added or tested for intersection (`over`), and `api_z_bottom` when it is removed (`under`).
  - An unrepresentable written lvalue zone becomes top and the write is made weak (`lval_info`, lines 347-363).
- **Printing (lines 119-137).** The reverse conversion is used only by `pretty`.
- **`model_env` (lines 146-177).** Base kind and validity are read from `Base.validity`. A base the adapter has not seen is described as `VInvalid`, for which the core's `z_of_bases` returns the whole base (`IItvTop`), the sound side.
- **Statements and `postdom` (lines 181-193).** Statements are `sid`s. `postdom cur s` is `Dominators.postdominates cur s`, the same test as native `filter_active_tainted_assumes`. An unknown sid answers `false`, which keeps the assume (sound).
- **Datatype (lines 197-330).** States are canonicalised: namespace map, zone maps, base sets and assume sets are sorted and deduplicated, and interval lists sorted. `compare`, `equal` and `hash` are structural on that canonical form, so they are mutually consistent.
- **Frama-C plumbing mirrored from native (lines 342-385).** `lval_info` is native `lval_deps`, `dont_taint_singleton` is native (honours `-eva-taint-singletons`), and `deps_of_exp` is `PreciseDepsOf.deps_of_exp` on the valuation's `find_loc_def`.
  - Argument binding in `start_call` uses the formal's `zone_of_varinfo` (singleton), as native `assign_aux` on `Var formal` does.
- **#44 callee zone (lines 546-563).** The callee lhost is read from the call statement (`Call (_, Var f, ...)` is direct and gives a bottom zone; `Call (_, Mem e, ...)` is indirect). For an indirect call the zone is the dependencies of `e`. A plain variable is read with `zone_of_varinfo`; other lvalues go through the valuation, whose default for an unevaluated lvalue is the top location (sound).
- **#47 auto-taint (lines 450-540).** These lines mirror native `add_call_auto_taint`: same function lists, `fc_stdlib_generated` and string-literal test, `%` count. The zone tainted for each pointed buffer, however, is the core's `api_ts_auto_taint_buf` (the whole valid extent of each pointed base). It is added to namespace `auto` with `api_mt_acsl_taint [auto] ATDirect`, because the core exports no multi-state auto-taint wrapper and `ts_auto_taint_buf` is single-state. A garbled pointer gives `api_z_top`.
- **`lhs_indirect` for `logic_assign` (#45, lines 646, 761-790, 1006-1016, 1064-1072).** The leaf `logic_assign` has no cvalue state, so the ACSL hook overrides the product's `logic_assign`. From the cvalue pre-state it computes `Eval_terms.tlval_deps env_assigns(pre) term`, the locations read to compute the assigned address, and passes that zone to the leaf through a reset-on-exit reference.
  - If the reference is unset (hook absent), the leaf uses `api_z_top` and warns.
  - `\result` gives bottom, and a logic evaluation error gives top.
  - A `\from` dependency marked `indirect` is passed to the core as part of `lhs_indirect` (it can only control-taint). A `\from &x` dependency (`Address`) contributes nothing, as in native, because a constant address carries no taint.
- **Secure-flow warnings (lines 389-447).** These are diagnostics only and never change the state. The booleans are the core's own answers on the `private` namespace (`api_ts_filter_assumes`, `api_ts_eval_deps`, `api_ts_is_in_tainted_scope`, `api_ts_intersects`), recombined with the same disjunction as `ts_assign_aux`, so the warning text matches native. Warning categories are `verified-secure-flow:*`.
- **ACSL hook (lines 846-1082).** This mirrors native `interpret_taint_logic`, keyed on this domain's `key` and the cvalue key. It does not re-register the builtins: native `taint_domain.ml` registers `\tainted*`, `security_status`, `public`/`private` and the `taint`/`taints` extensions at load time even when the native domain is disabled.
  - Predicate structure (`Pand`/`Por`/`Pnot`) is walked in the adapter as native does. The leaves go to the core.
  - For `interpret_acsl_extension`, the adapter first delegates to the wrapped domain. Native returns the state untouched for non-taint extensions instead, which drops other domains' interpretation.

### Where the core does not compute what Eva needs (fallbacks)

| What | Where | Fallback |
| :--- | :--- | :--- |
| Recursion: the core models no base substitution (`Eval.recursion.substitution`) | `rename_bases`, lines 590-606; `start_call` line 709; `finalize_call` line 739 | Renaming composed from core operations at whole-base granularity: the namespaces in which any bit of `src` is data- (resp. control-) tainted (`api_mt_taint_names_by_kind`) taint the whole `dst` directly (resp. indirectly) (`api_mt_acsl_taint`), after both are removed (`api_mt_remove_bases`). This over-approximates and is not covered by a core theorem. |
| Recursion: argument and callee dependencies are computed on the caller's expressions but evaluated by the core on the renamed state, and the core binds formals in order although they are the same bases as the caller's variables | `redirect`, `recursive_arguments`, lines 608-643; `start_call` lines 722-726 | A dependency zone that meets a renamed original also gets its copy (`api_z_intersects`, `api_z_join`). An argument whose dependencies meet a formal bound by an earlier argument gets top dependencies, which over-approximate the caller's value. Without this, `rec(n - 1, s)` would read the renamed-away `s` as untainted, and `swap(n - 1, b + 0, a + 0)` would read the new binding of `a`. Adapter logic, not covered by a core theorem. |
| Recursion: caller's non-address-taken locals of the recursive function (`withdrawal`) | `finalize_call`, lines 733-744 | Restored from `pre` with the core's `api_mt_filter` then `api_mt_reuse`. This is adapter sequencing of proved operations, not proved as a whole. It is sound because those variables are not address-taken (Eva's own criterion), so the callee cannot change them. The core's `mt_leave_scope true` alone does not fix #33 (see (b)). |
| `leave_scope`'s `is_recursive` flag | `is_recursive`, lines 572-579 | `kf` occurs more than once in `Current_callstack`. If the callstack is unavailable, the answer is `true` (keep the state, the core's sound branch). |
| `logic_assign None` (used by `auto_loop_unroll` and `Domain_builder` on hypothetical states) | line 763 | State unchanged, as native. The core has no operation for it. |
| `Frees` / `Allocates` clauses | line 764 | State unchanged, as native. |
| `extract_expr` / `extract_lval` | lines 672-674 | `Cvalue.V.top`, as native (the domain infers no value). |
| `-eva-secure-flow` auto-enabling | registration, line 832 | Not auto-enabled. Native `taint` auto-enables on `-eva-secure-flow`, so a secure-flow run with `verified-taint` also runs native `taint`, and its hook also answers predicates. Secure-flow is kept out of the defect cases. |
| Trace-partitioning fix for #48 (`ts_slevel_postdom_fixed`) | not in the API | Not used: the operation is not exported by `TaintApi.v`, and the engine does not offer a hook at the postdominator of a partitioned branch. |

No `Obj.magic`, no `assert false`; `==` only in the `DROPIN_FAST_PATH=1` short-cuts `join a a` and `is_included a a` (lines 666-667).

## (b) Per-issue defect locus and observed results

`V` = `Valid`, `U` = `Unknown`. The defect line is the `check` that is concretely false; native `V` is the unsound answer.

| Issue | Reproducer, args | Native | Verified | Locus | Eliminated? |
| :--- | :--- | :---: | :---: | :--- | :--- |
| #33 | `33_rec_unscope.c`, `-eva-unroll-recursive-calls 2` | V | U | Native ignores `recursion` in `start_call`/`finalize_call` (`taint_domain.ml:476-488,544-548`) while `leave_scope` removes the shared base (`773-775`). The core replaces `leave_scope`, but it is the adapter's `withdrawal` restore (core `filter` + `reuse`) that fixes this witness: with the restore removed, the verified run still reports `V` (checked), because the callee's `int loc = 0` strongly untaints the shared base before any scope exit. | Yes, by adapter sequencing of core operations |
| #33 (address-taken variant) | `33_rec_addr_taken.c`, `-eva-unroll-recursive-calls 3` | V | U | Same native code. The deepest frame writes the secret into the caller's renamed copy of `loc`. Fixed by the adapter's base renaming (composed from core operations). | Yes, by the adapter |
| #33 (argument variants) | `33_rec_args.c`, `-eva-unroll-recursive-calls 3` | V, V | U, U | Same native code. In `swap(n - 1, b, a)` and `swap(n - 1, b + 0, a + 0)`, the formals are bound in order on the caller's own bases, so `b` reads the new `a`. Fixed by the adapter's `redirect` and `recursive_arguments`. `pass(n - 1, s)` gives `U` on both (control). | Yes, by the adapter |
| #34 | `34_memexec_acsl.c`, default | V | V | The output-base set is computed by native `mem_exec.ml:150-183` from Inout, which excludes `g` (only modified by `/*@ taint g; */`). The core's `mt_filter` keeps exactly the given bases (its fix only preserves `ts_assumes`/`ts_tainted_call`), and `mt_reuse` copies only those bases. So the cache replay still loses `g`. `-eva-no-memexec` gives `U` on both (control). A fix would need Mem_exec to include domain-modified bases, or `relate` to report them. The core models `relate` as the empty set, so the adapter does not override it. | No: native Mem_exec code, plus a core `filter`/`reuse` precondition that Eva does not meet |
| #43 | `43_is_included.c`, default | V | U | `LatticeSingleTaint.is_included` (`taint_domain.ml:232-235`), replaced by `api_mt_is_included` (`ts_is_included` checks `ts_assumes` and `ts_tainted_call`). | Yes, by the core |
| #44 | `44_fnptr_call.c`, default | V | U | `TransferSingleTaint.start_call` (`476-488`), replaced by `api_mt_start_call` with the callee zone. | Yes, by the core (callee zone from the adapter) |
| #45 (control scope) | `45_logic_assign_ctrl.c`, default | V | U | `logic_assign_per_taint` (`708-731`), replaced by `api_mt_logic_assign` (control taint under a tainted scope). | Yes, by the core |
| #45 (LHS index) | `45_logic_assign_lhs.c`, default | V | U | Same native code, replaced by `api_mt_logic_assign`. The `lhs_indirect` zone comes from Eva's `tlval_deps` through the hook. | Yes, by the core plus the hook |
| #46 | `46_logic_assign_indirect.c`, default | V | U | Same native code, replaced by `api_mt_logic_assign` (control dependencies stay in `ts_control`). | Yes, by the core |
| #47 | `47_auto_taint_fgets.c`, `-eva-taint-auto` | V | U | `arg_to_zone` (`506-513`). The buffer zone is now `api_ts_auto_taint_buf`. | Yes, by the core |
| #47 (`scanf("%s")` variant) | `47_auto_taint_scanf.c`, `-eva-taint-auto` | V | U | Same native code, reached through the variadic `scanf` path. | Yes, by the core |
| #48 | `48_slevel_one_sided.c`, `-eva-slevel 2` | V | V | Per-trace control dependency under engine trace partitioning (`417-436,444-459`). The core's `ts_filter_assumes`/`ts_assign` behave like native on each trace, and the core's fixed model `ts_slevel_postdom_fixed` is not exported. Without slevel both report `U` (control). | No: the fix is not in the core API, and the partitioning is native engine code |

Summary: 13 defect witnesses across the 8 issues.

- **Eliminated in live Eva:** #43, #44, #45 (both witnesses), #46 and #47 (fgets and scanf), all by the core.
- **Eliminated by the adapter, not by a core theorem:** #33 (all four witnesses). The fix is adapter-level composition of core operations (withdrawal restore, base renaming, argument redirection).
- **Not eliminated:** #34 and #48.

`redirect` was added after review found that the renaming alone would let the core read a directly passed, renamed argument (`pass(n - 1, s)`) as untainted, which is less sound than native. That pre-fix build was not run. `33-rec-args-pass` now covers the case.

## (c) Precision versus native

On every control case native and verified agree, except one: `46-logic-assign-indirect-control` (`!\tainted_directly(out)`) is `Unknown` with native and `Valid` with verified. That is concretely true: `out` only depends on `secret` through control flow. Native puts the `\from` result in the data zone. The other differences are listed below.

- **Auto-taint is whole-base.** On a small `scanf`/`getchar` program with `-eva-taint-auto`:
  - `scanf("%d", &pr.a)` taints all of `pr`, so `!\tainted(auto:pr.b)` goes from `Valid` (native) to `Unknown`.
  - `scanf("%d %7s", &x, s)` taints all of `s`, so `!\tainted(auto:s3)` with `s3 = s[3]` goes from native `Valid` to `Unknown`. This is concretely tainted, so native's answer is the scanf form of #47.
- **Positive `\tainted` reduction.** It taints the over-approximated zone and creates missing namespaces (the core's `mt_acsl_taint`). Native taints the under-approximation in existing namespaces only. This gives more taint, not observed in the cases.
- **Recursion with address-taken locals.** The renaming is whole-base. On `33_rec_addr_taken.c`, the control `rec_addr` (which only stores values of `n`) stays `Valid` with both.
- **`ts_top` has `ts_tainted_call = true`** (native top has `false`). This only matters if the state reaches top, which never happened on the programs tried.
- **ACSL reduction.** `assert !\tainted(a)` untaints `a`: a following `check !\tainted(a)` is `Valid` and `check !\tainted(b)` stays `Unknown`. A false `assert \tainted(c)` is `Invalid or unreachable` and makes the rest `Dead`. Both domains agree on this.
- **A mixed program** gave identical statuses for native and verified on 11 checks (struct field, array cells, tainted index, loop sum, pointer chosen by `secret`, calls returning a constant or their argument).

## (d) New Frama-C defects (item 1 tracked as issue #180)

1. **Kernel crash on a `private`/`public` type attribute on a formal parameter.** The crash is at `kernel_base/internals/typing/translate_lightweight.ml:94`, an `assert (List.length p.l_profile = List.length args + 1)` failure. Eva's taint domain registers logic constants `private` and `public` (0-ary) and the AST attributes of the same names. `annotateFunFromDeclspec` then treats a formal's attribute named like a logic function as a lightweight annotation and asserts an arity it does not have.
   - This makes `-eva-secure-flow` unusable on its main use case: private formals, also through a `typedef int __attribute__((private)) priv_int;`. Locals and globals with the attribute do not crash.
   - Reproducer (`frama-c crash_min.c`, no option needed):

     ```c
     void f(int __attribute__((private)) key) { (void)key; }
     int main(void) { f(1); return 0; }
     ```

   - Observed: `[kernel] Unexpected error (File "src/kernel/internals/typing/translate_lightweight.ml", line 94, characters 15-21: Assertion failed).` The same happens with `public`; an unknown attribute `foo` only warns.
   - This crash also prevented an end-to-end check of the adapter's secure-flow mirroring on private formals.
2. **Variants of existing issues, not new root causes:**
   - **#33, address-taken recursion** (`33_rec_addr_taken.c`): native proves `!\tainted(out2)` although `out2 == secret2`.
   - **#33, argument binding in recursive calls** (`33_rec_args.c`): native proves `!\tainted(out2)` and `!\tainted(out3)` for swapped arguments.
   - **#47 for `scanf("%s")`** (`47_auto_taint_scanf.c`): native proves `!\tainted(auto:s3)` for `s3 = s[3]` after `scanf("%d %7s", &x, s)`.
