# Stage 50 Plan: `EvaGap_core` (Remaining Unmodeled Eva Regions and Residual TCB Gaps)

## 1. Mission and Audit Scope

This plan documents the upstream audit, live defect hunting, module architecture, and pure Rocq API specification for Stage 50 (`EvaGap_core`, directory [`../eva-gap-verified/`](../eva-gap-verified/)). All upstream inspections and live executions targeted **vanilla upstream Frama-C `35.0~~dev` (Bromine)** (`e9c3c961da`, clean `master` snapshot in `../frama-c-verified` and offline Docker image `framac-dropin-src:local`), checked against the existing 421 GitHub issues (`#1`--`#421`) on `Harvester57/Frama-C-verification` to guarantee zero duplicate filings.

The stage covers four remaining Eva verification areas:

1. **Area 1 (Pointer/Garbled-Mix Memory + `Int_set` + `Offsm_value`)**: `src/kernel/services/abstract_interp/{addresses,base,cvalue,int_set,int_val,lattice_bounds,offsetmap}.ml`, `plugins/eva/src/values/{cvalue_forward,offsm_value,value_product}.ml`, `plugins/eva/src/domains/offsm_domain.ml`.
2. **Area 2 (Unmodeled Concurrency, Engine, and Domain Subsystems)**: `plugins/eva/src/engine/concurrency/{mqueue,mutex,thread,concurrency}.ml`, `plugins/eva/share/eva/mthread_{interrupts,pthread,queue}.c`, `plugins/eva/src/mthread/mt_analysis_fixpoint.ml`, `plugins/eva/src/engine/{transfer_specification,function_calls,recursion,signal,inout_access,transfer_inout}.ml`, `plugins/eva/src/domains/{inout_domain,simple_memory,hcexprs,domain_mode,domain_builder}.ml`, `plugins/eva/src/domains/cvalue/{builtins_split,builtins_watchpoint,locals_scoping}.ml`.
3. **Area 3 (Unmodeled Partitioning, Widening, and CFG Automata Internals)**: `plugins/eva/src/partitioning/{auto_loop_unroll,split_return,path_partitioning_heuristic,per_stmt_slevel}.ml`, `plugins/eva/src/partitioning/basic_analysis/{basic_access,basic_analysis,basic_locations}.ml`, `plugins/eva/src/ast/eva_automata.ml`, `plugins/eva/src/utils/widen.ml`.
4. **Area 4 (24 Structural Glue Fixes + Adapter/Float/Field Boundaries)**: [`../dropin-integration/eva_ext_patch/TCB_AUDIT.md`](../dropin-integration/eva_ext_patch/TCB_AUDIT.md) Section 3B (`24` defects), [`../dropin-integration/eva_plugins/verified_symbolic_locs/verified_symbolic_locs.ml`](../dropin-integration/eva_plugins/verified_symbolic_locs/verified_symbolic_locs.ml), [`../dropin-integration/eva_plugins/verified_equality/verified_equality.ml`](../dropin-integration/eva_plugins/verified_equality/verified_equality.ml), `src/lib/arithmetic/rational.ml`, `plugins/eva/src/values/non_integer_arithmetic/{field_interval,IEEE754}.ml`, `plugins/eva/src/domains/numerors/{domain,value}.ml`, `src/kernel/services/abstract_interp/fval.ml`, `plugins/eva/src/domains/cvalue/builtins_float.ml`.

---

## 2. Prioritized Live Bug-Hunting Dossier (`10` Newly Confirmed Defects: `#430`--`#439`)

Every defect below was verified live on vanilla Frama-C `35.0~~dev` inside offline `framac-dropin-src:local` (`--network=none`) alongside a paired control (and `gcc -std=c99 -O0` execution where applicable), and immediately tracked on `Harvester57/Frama-C-verification`.

### Summary Table

| ID | GitHub Issue | Area | Class | Upstream File & Lines (`35.0~~dev`) | Negative-Witness Theorems (`NegativeWitnesses.v`) |
| :--- | :---: | :---: | :--- | :--- | :--- |
| `EG-1` | `#430` | 1 | Soundness | `src/kernel/services/abstract_interp/base.ml:160-171` (`alignof`) | `refute_buggy_base_alignof_abs_bits`, `fixed_base_alignof_abs_bytes_satisfies_spec` |
| `EG-2` | `#431` | 1 | Soundness | `src/kernel/services/abstract_interp/base.ml:303-322` (`final_empty_struct`) | `refute_buggy_final_empty_struct_nested_and_union`, `fixed_final_empty_struct_satisfies_spec` |
| `EG-3` | `#432` | 1 | Soundness | `src/kernel/services/abstract_interp/addresses.ml:377-401` (`Bits.convert_absolute_addresses`) | `refute_buggy_convert_abs_adjacent_oob`, `fixed_convert_abs_satisfies_spec` |
| `EG-4` | `#433` | 1 | Soundness | `src/kernel/services/abstract_interp/int_set.ml:594-615,647-655` (`complement_under`, `scale`, `mul`) | `refute_buggy_int_set_complement_under_unclamped`, `fixed_int_set_complement_under_satisfies_spec`, `refute_buggy_int_set_scale_zero_dup`, `fixed_int_set_scale_satisfies_spec` |
| `EG-5` | `#434` | 2 | Soundness | `plugins/eva/share/eva/mthread_pthread.c:50-53,66-72` (`pthread_mutex_trylock`, `pthread_join`) | `refute_buggy_mthread_trylock_and_join`, `fixed_mthread_trylock_and_join_satisfies_spec` |
| `EG-6` | `#435` | 2 | Soundness | `plugins/eva/src/engine/recursion.ml:33-55` (`check_spec`) | `refute_buggy_recursion_check_spec_skips_unknown_requires`, `fixed_recursion_check_spec_satisfies_spec` |
| `EG-7` | `#436` | 2 | Soundness | `plugins/eva/src/domains/inout_domain.ml:163-178,256-259` (`effects_assign`, `overwrite`) | `refute_buggy_inout_domain_volatile_and_overwrite`, `fixed_inout_domain_satisfies_spec` |
| `EG-8` | `#437` | 2 | Crash | `plugins/eva/src/domains/simple_memory.ml:144-147` (`Make_Memory.remove`) | `refute_buggy_simple_memory_remove_top_crash`, `fixed_simple_memory_remove_satisfies_spec` |
| `EG-9` | `#438` | 2 | Crash | `plugins/eva/src/domains/domain_mode.ml:20-29`, `domain_builder.ml:344-345` (`Mode.pretty`) | `refute_buggy_domain_mode_missing_pretty_crash`, `fixed_domain_mode_pretty_satisfies_spec` |
| `EG-10` | `#439` | 4 | Soundness | `src/lib/arithmetic/rational.ml:36-78`, `plugins/eva/src/values/non_integer_arithmetic/IEEE754.ml:587-590` (`Rational.of_string`) | `refute_buggy_rational_of_string_hex_and_zero_exp`, `fixed_rational_of_string_satisfies_spec` |

---

### Detailed Defect Records

#### `EG-1` (`#430`, Soundness, Area 1): `Base.alignof` returns bit offset instead of byte alignment for `Absolute` bases
- **Upstream**: `src/kernel/services/abstract_interp/base.ml:160-171` (line 164; `start` stored in bits at lines 94, 208-209).
- **Root Cause**: `create_absolute_base` stores `start = Z.mul 8z min` (in bits), whereas `Base.alignof` returns byte alignment (`Cil.bytesAlignOf` / `Cil.bytesAlignOfVarinfo` for C variables) yet returns `Z.to_int_opt start |> Option.value ~default:1` for `Absolute { start }` without dividing by `Bit_utils.sizeofchar ()` (`8`). Every absolute base therefore has its reported alignment inflated by 8x; odd byte address `0x1001` (`4097`) reports `Base.alignof = 32776` (`0 mod 8`).
- **Live Witness (OCaml API probe on `frama-c.kernel`)**: Setting `Kernel.AbsoluteValidRange.set ["0x1001-0x1010"]` yields `ABS_START_BITS=32776 ABS_START_BYTES=4097 BASE_ALIGNOF=32776 MOD8=0`.
- **Paired Control**: `Base.alignof` on global `int` varinfo yields `INT_ALIGNOF=4` (bytes, not 32 bits).
- **Verified Fix**: Compute byte start `Z.ediv start (Bit_utils.sizeofchar ())` (and its greatest power-of-two byte alignment divisor, or byte address when non-zero; `1` on overflow).

#### `EG-2` (`#431`, Soundness, Area 1): `Base.final_empty_struct` skips nested empty structs (false dead code) and misclassifies unions (missed OOB alarm)
- **Upstream**: `src/kernel/services/abstract_interp/base.ml:303-322` (and consumer `last_valid_offset` at lines 340-346).
- **Root Cause**: In `TComp compinfo`: (1) checks `Cil.bitsSizeOf last_field.ftype = 0` without recursing `final_empty_struct last_field.ftype`, rejecting valid size-0 reads at offset `max + 1` of nested structs ending in an empty struct; (2) omits `compinfo.cstruct`, treating `union U { int a; struct Empty e; };` as ending in an empty struct at `max + 1` even though union members all start at offset `0`.
- **Live Witness A (false dead code)**:
  ```c
  struct Empty {};
  struct Inner { int x; struct Empty e; };
  struct Outer { int a; struct Inner inner; };
  int main(void) {
    struct Outer o = { 1, { 2, {} } };
    struct Empty e2 = o.inner.e;
    (void)e2;
    //@ assert o.a == 1;
    return 0;
  }
  ```
  `gcc -std=c99 -O0` exits `0`. Vanilla `frama-c -machdep gcc_x86_64 -eva` emits `out of bounds read. assert \valid_read(&o.inner.e)` (`final status invalid`) and `NON TERMINATING FUNCTION`.
  Paired control A (`struct Inner in = { 2, {} }; struct Empty e2 = in.e;`): 0 alarms, `1 valid`, exits `0`.
- **Live Witness B (missed OOB alarm)**:
  ```c
  struct Empty {};
  union U { int a; struct Empty e; };
  int main(void) {
    union U u = { 1 };
    struct Empty *p = (struct Empty *)((char *)&u + sizeof(u));
    struct Empty e2 = *p;
    (void)e2;
    return 0;
  }
  ```
  Vanilla `frama-c -machdep gcc_x86_64 -eva` reports `0 alarms generated by the analysis`.
  Paired control B (`union U2 { struct Empty e; int a; };`): emits sure invalid `out of bounds read. assert \valid_read(p);`.
- **Verified Fix**: For `TComp compinfo`, return `false` if `not compinfo.cstruct` (unless all union fields have size 0, in which case validity is already `Empty`); for structs with fields `l`, check `Cil.bitsSizeOf last_field.ftype = 0 || final_empty_struct last_field.ftype`.

#### `EG-3` (`#432`, Soundness, Area 1): `Addresses.Bits.convert_absolute_addresses` maps adjacent range boundary to one-past-the-end of preceding range
- **Upstream**: `src/kernel/services/abstract_interp/addresses.ml:377-401`.
- **Root Cause**: Narrows candidate offsets against `Base.valid_offset Object_pointer base` (`[0 .. size]`, inclusive of one-past-the-end `size`). For adjacent ranges `0x1000-0x100F,0x1010-0x101F`, address `0x1010` maps to BOTH `&4096 + 128` (one-past-the-end of range 1, invalid for `Read`/`Write`) and `&4112 + 0` (start of range 2, valid).
- **Live Witness**:
  ```c
  int main(void) {
    volatile char *p = (volatile char *)0x1010;
    *p = 42;
    char c = *(char *)0x1010;
    return c;
  }
  ```
  Vanilla `frama-c -eva -absolute-valid-range 0x1000-0x100F,0x1010-0x101F` emits 2 invalid memory access alarms and marks `assert \valid_read((char *)0x1010)` with `final status invalid`.
- **Paired Control**: `-absolute-valid-range 0x1000-0x100E,0x1010-0x101F` yields `0 alarms generated by the analysis`.
- **Verified Fix**: Map strict interior offsets `[0 .. size - 1]` to their containing absolute range first, and only bind one-past-the-end offsets `size` to range `i` when that byte address does not lie inside range `i + 1`.

#### `EG-4` (`#433`, Soundness, Area 1): `Int_set.complement_under` unclamped out-of-range outputs and `Int_set.scale`/`mul` by 0 duplicates
- **Upstream**: `src/kernel/services/abstract_interp/int_set.ml:594-615` (`complement_under`) and `int_set.ml:647-655` (`scale`, `mul`).
- **Root Cause**: (1) `complement_under ~min ~max set` never filters `set` to `[min..max]`, so out-of-range elements produce intervals outside `[min..max]` (same root bug as `#1` in `Int_interval`, unfixed in `Int_set`); (2) `scale f s` tests `Z.(f >= 0z)` instead of checking `Z.is_zero f`, so `scale 0` and `mul _ [| 0 |]` produce duplicate zeros `[| 0; 0; ... |]`, corrupting `Int_set`'s strictly-increasing array invariant.
- **Live Witness (OCaml API probe on `frama-c.kernel`)**:
  - `Int_set.complement_under ~min:0 ~max:10 {100}` -> `Top(0..99, mod 1)` (89 elements outside `[0..10]`).
  - `Int_set.complement_under ~min:0 ~max:10 {-50}` -> `Top(-49..10, mod 1)` (49 elements outside `[0..10]`).
  - Paired control `Int_set.complement_under ~min:0 ~max:10 {5}` -> `Set({0; 1; 2; 3; 4})`.
  - `Int_set.scale 0 {1; 2}` -> `{0; 0}` (`len=2`), `Int_set.mul {1; 2} {0}` -> `Set({0; 0})` (`len=2`).
- **Verified Fix**: Filter `set` to `min <= x <= max` before gap computation (returning `` `Bottom `` if `min > max`); handle `Z.is_zero f` in `scale` by returning `zero` (`[| 0 |]`).

#### `EG-5` (`#434`, Soundness, Area 2): Mthread pthreads stubs (`pthread_mutex_trylock` never returns `EBUSY`; `pthread_join` overwrites returned pointer with `int`)
- **Upstream**: `plugins/eva/share/eva/mthread_pthread.c:50-53` (`pthread_mutex_trylock`) and `66-72` (`pthread_join`).
- **Root Cause**: `pthread_mutex_trylock` calls blocking `Frama_C_mutex_lock` and only returns `0` or `EINVAL` (never `EBUSY = 16`), marking contention branches dead. `pthread_join` assigns `*thread_return = NON_DET_JOIN;` where `NON_DET_JOIN` is `extern volatile int`, discarding any pointer returned by the joined thread.
- **Live Witness A (`trylock`)**: Under `-eva -mthread -mt-threads-lib pthreads -eva-slevel 15`, `worker` locks/unlocks `m` concurrently while `main` calls `r = pthread_mutex_trylock(&m); if (r == EBUSY) hit_ebusy = 1; //@ check hit_ebusy == 0;`. Vanilla Frama-C computes `hit_ebusy in {0}` and proves `//@ check hit_ebusy == 0;` **Valid**.
- **Live Witness B (`join`)**: Under `-eva -mthread -mt-threads-lib pthreads -eva-slevel 15`, `worker` returns `&global_val`; `if (pthread_join(t, &ret) == 0) { int v = *(int *)ret; }` emits sure invalid `out of bounds read. assert \valid_read((int *)ret)` (`final status invalid`). Paired control (direct `ret = worker(0)`) has 0 alarms and proves `v == 42` Valid (`gcc` exits `42`).
- **Verified Fix**: Model `pthread_mutex_trylock` non-deterministically returning `EBUSY` (leaving mutex unlocked by caller) or acquiring the lock; track joined thread return values (preserving base pointers) in `pthread_join` and synchronize joined thread writes via happens-before merge.

#### `EG-6` (`#435`, Soundness, Area 2): `Recursion.check_spec` skips `mark_unknown_requires` when recursive function lacks `assigns`
- **Upstream**: `plugins/eva/src/engine/recursion.ml:33-55`.
- **Root Cause**: `check_spec` only calls `mark_unknown_requires kinstr kf funspec` in the `else` branch of `if List.for_all (fun b -> b.b_assigns = WritesAny) funspec.spec_behavior`. When a recursive function has a `requires` clause and no `assigns` clause, recursive calls beyond `-eva-unroll-recursive-calls` never mark the precondition `Dont_know`.
- **Live Witness**:
  ```c
  /*@ requires n >= 0; */
  int rec(int n) {
    if (n == 5) return rec(4);
    if (n == 4) return rec(3);
    return rec(n - 10); // calls rec(-7) at depth 2!
  }
  int main(void) { return rec(5); }
  ```
  Vanilla `frama-c -eva -eva-unroll-recursive-calls 1 -eva-warn-key assigns:missing=active -report` reports `Preconditions: 2 valid 0 unknown`, `[ Valid ] Pre-condition`, `3 Completely validated`.
- **Paired Control**: Adding `assigns \nothing;` yields `Preconditions: 1 valid 1 unknown`, `1 Completely validated, 2 To be validated`.
- **Verified Fix**: Call `mark_unknown_requires kinstr kf funspec` unconditionally whenever `check_spec` triggers specification fallback for recursion.

#### `EG-7` (`#436`, Soundness, Area 2): `Inout_domain` adds volatile writes to `under_outputs` and `overwrite` omits `over_inputs`/`operational_inputs`
- **Upstream**: `plugins/eva/src/domains/inout_domain.ml:163-178` (`Transfer.effects_assign`) and `256-259` (`Domain.overwrite`).
- **Root Cause**: (1) `effects_assign` sets `under_outputs = outputs` whenever `Precise_locs.cardinal_zero_or_one lv.Eval.lloc`, ignoring `volatile` qualification; `catenate` then subtracts `v` from `operational_inputs` on `v = 1; r = v;`. (2) `Domain.overwrite` updates `over_outputs` only and leaves `over_inputs` and `operational_inputs` unchanged when a restricted/skipped function executes.
- **Live Witness**:
  ```c
  #include <__fc_builtin.h>
  volatile int v;
  int r;
  void f(void) { v = 1; r = v; Frama_C_dump_each(); }
  int main(void) { f(); return r; }
  ```
  Vanilla `frama-c -eva -eva-domains inout -eva-msg-key d-inout` prints `Sure outputs: v; r` and `Operational inputs: \nothing`.
- **Paired Control**: Removing `v = 1;` prints `Sure outputs: r` and `Operational inputs: v`.
- **Verified Fix**: Guard `under_outputs` with `exact_outputs && not (valuation.is_volatile (`Lval lv.Eval.lval))`; in `overwrite`, widen `over_inputs` and `operational_inputs` conservatively (or use `by` inputs when provided, `Memory_zone.top` otherwise).

#### `EG-8` (`#437`, Crash, Area 2): `Simple_memory.Make_Memory.remove` raises uncaught `Abstract_interp.Error_Top`
- **Upstream**: `plugins/eva/src/domains/simple_memory.ml:144-147` (called from `Make_Domain.logic_assign` at line 304 and `bind_loc` at line 210).
- **Root Cause**: `Make_Memory.add` (line 138) and `Make_Memory.find` (line 161) catch `Abstract_interp.Error_Top`, whereas `Make_Memory.remove` calls `Addresses.Bits.fold_bases remove loc.addr state` unguarded.
- **Live Witness (OCaml API probe on `frama-c-eva.core`)**: `SM.remove Precise_locs.loc_top SM.top` raises `Frama_c_kernel_base.Abstract_interp.Error_Top`.
- **Paired Control**: `SM.add Precise_locs.loc_top Cil_const.intType ProbeVal.top SM.top` catches `Error_Top` and returns `empty` (`OK`).
- **Verified Fix**: Wrap `Addresses.Bits.fold_bases remove loc.addr state` in `try ... with Abstract_interp.Error_Top -> empty`.

#### `EG-9` (`#438`, Crash, Area 2): `Domain_mode.Mode` omits `pretty`, crashing `Frama_C_dump_each` under `-eva-domains-function`
- **Upstream**: `plugins/eva/src/domains/domain_mode.ml:20-29` and `plugins/eva/src/domains/domain_builder.ml:344-345`.
- **Root Cause**: `Domain_mode.Mode` inherits `Datatype.Serializable_undefined` without defining `pretty`. `Domain_builder.Restrict` derives `pretty` from `Datatype.Pair_with_collections (Domain) (Mode)`, so `Frama_C_dump_each()` with `-eva-domains-function <dom>:<fn>` and `-eva-msg-key d-<dom>` calls `Datatype.undefined` (`Assert_failure` at `src/lib/datatype/datatype.ml:74`, exit code `125`).
- **Live Witness**: `frama-c -eva -eva-domains inout -eva-domains-function inout:main -eva-msg-key d-inout` on a file calling `Frama_C_dump_each()` aborts with `FC_EXIT=125`.
- **Paired Control**: Same file without `-eva-domains-function inout:main` dumps `# inout:` cleanly with `FC_EXIT=0`.
- **Verified Fix**: Define `let pretty fmt m = Format.pp_print_string fmt (to_string m)` in `Domain_mode.Mode`.

#### `EG-10` (`#439`, Soundness, Area 4): `Rational.of_string` misparses C99 hex floats as `0` and `0e<huge>` as `+inf`
- **Upstream**: `src/lib/arithmetic/rational.ml:36-78` and `plugins/eva/src/values/non_integer_arithmetic/IEEE754.ml:587-590`.
- **Root Cause**: `Rational.of_string` uses an unanchored decimal-only regex `\([+-]?\)\([0-9]*[.]?[0-9]*\)`; on `"0x1.8p+1"` it stops at `'x'` and returns `0`. Also, on `Too_large` exponents it returns `pos_inf` even when the mantissa is `0` (`"0.0e99999999999999999999"` -> `+inf`). In Numerors, `double x = 0x1.8p+1;` becomes exact `0.0`, causing `if (x == 3.0)` to collapse to `Bottom`.
- **Live Witness**:
  ```c
  int main(void) {
    double x = 0x1.8p+1;
    if (x == 3.0) { return 1; }
    return 0;
  }
  ```
  `gcc -std=c99 -O0` exits `1`. Vanilla `frama-c -eva -eva-domains numerors` reports `NON TERMINATING FUNCTION`.
  OCaml probe: `Rational.of_string "0x1.8p+1" = 0`, `Rational.of_string "0.0e99999999999999999999" = +inf`.
- **Paired Control**: Replacing `0x1.8p+1` with `3.0` reports `__retres in {1}` (and `Rational.of_string "3.0" = 3`).
- **Verified Fix**: Support C99 hex floats (`0[xX]...p[+-]...`) with exact binary scaling `m * 2^e`, return `0` when mantissa is `0` regardless of exponent magnitude, and enforce full-string consumption (rejecting unknown suffixes or trailing garbage).

---

### Audited-Clean Notes (Inspected Files Without New Defects Beyond `#1`--`#421`)

- **Area 1**:
  - `src/kernel/services/abstract_interp/lattice_bounds.ml`: Clean monadic `Bottom`/`Top`/`TopBottom` lattice combinators; no new defects.
  - `plugins/eva/src/values/value_product.ml`: `narrow_any_truth` match order handles `` `Unknown, `Unknown `` before `` `TrueReduced ``; `resolve_functions` combines alarm flags with `&&` (sound).
  - `plugins/eva/src/values/offsm_value.ml` & `plugins/eva/src/domains/offsm_domain.ml`: Existing defects `#35`--`#41` cover `merge_list`, `read_bit`, `sign_bit`/`signed_default`, `bnot` float crash, mismatched-width crash, `store` `size = Top` crash, and `strengthen_v` omission; no additional live soundness bug found (CIL lowers `(_Bool)e` to `e != 0` before `Offsm_value.forward_cast`).
  - `src/kernel/services/abstract_interp/int_val.ml` (`BitwiseOperator`): Tested `extract_bit` / `reduce_bit` modulo interactions (`v1 = 4*k+1`, `v2 in {2;3}`) live with `-eva-ilevel 4` -- `Int_interval.reduce_bit` preserves soundness without bottom crash; `low_bit_mask` / `compute_modulo` / `compute_bound` sound.
  - `src/kernel/services/abstract_interp/cvalue.ml`: `forward_comp_int` is guarded by `are_comparable` in `cvalue_forward.ml`, preventing unsound `(uintptr_t)&x + off > 0u` reductions in live Eva (verified live).
- **Area 2**:
  - `plugins/eva/src/engine/concurrency/{mqueue,mutex,thread,concurrency}.ml`: Clean memoized identity tables (`ByName`/`ByCreationPoint`/`BySpawnPoint`/`ByInterruptHandler`); existing Mthread defects `#95`--`#103` already cataloged.
  - `plugins/eva/share/eva/{mthread_interrupts,mthread_queue}.c`: Minimal C stubs; note `__FRAMAC_MTHREAD_LOCK_LEVEL` in `mthread_interrupts.c` is global (modeled in `EvaGapMthreadExt.v` for interrupt-masking depth soundness).
  - `plugins/eva/src/mthread/mt_analysis_fixpoint.ml`: Fixpoint iteration loop and `store_written_value` widening covered by `#97`--`#103` and modeled for monotonicity/convergence in `EvaGapMthreadExt.v`.
  - `plugins/eva/src/engine/{transfer_specification,function_calls,signal,inout_access,transfer_inout}.ml`: Existing `#93`, `#124`--`#126` cover behavior status emission; `signal.ml` clean signal protection; `inout_access.ml` and `transfer_inout.ml` cleanly register read/write zones.
  - `plugins/eva/src/domains/hcexprs.ml`: `#117` already covers float `-0.0` vs `+0.0` hash-consing collision.
  - `plugins/eva/src/domains/cvalue/{builtins_split,builtins_watchpoint,locals_scoping}.ml`: `#107` and `#110` already cover `Z.Overflow` and non-constant watchpoint crashes; `builtins_split` on `const` verified non-collapsing (`Lmap.add_binding` does not reject `const` bases); `locals_scoping` properly catches escaping compound literals (`__constr_expr_0`).
- **Area 3**:
  - `plugins/eva/src/partitioning/{auto_loop_unroll,split_return,path_partitioning_heuristic,per_stmt_slevel}.ml`: Heuristic-only partitioning modules (cannot drop concrete traces because partition split/merge preserves state union); existing `#68`--`#71` cover `reset_store`, `flow_actions_v`, `find_next_branches`, and `widen_hints_ext`.
  - `plugins/eva/src/partitioning/basic_analysis/{basic_access,basic_analysis,basic_locations}.ml`: Lightweight heuristic pre-analysis; `MemLoc.compare` does not traverse cyclic AST nodes because distinct constructors compare by tag.
  - `plugins/eva/src/ast/eva_automata.ml` & `plugins/eva/src/utils/widen.ml`: Bourdoncle WTO index construction and widening hint visitor (`#145` already covers `dynamic_bases_of_lval` `Error_Top`).
- **Area 4**:
  - `plugins/eva/src/values/non_integer_arithmetic/field_interval.ml`: `between` guards `Scalar.is_valid` (`Q.UNDEF` -> `top`), cleanly absorbing `0 * inf` and `inf / inf`.
  - `src/kernel/services/abstract_interp/fval.ml` & `plugins/eva/src/domains/cvalue/builtins_float.ml`: `next_float`/`prev_float` on `Long_Double` conservatively return identity (`f'`), sound for strict-inequality backward reduction; existing `#4`, `#106`, `#108`--`#109`, `#130`--`#139` cover remaining float/Numerors issues.
  - `dropin-integration/eva_plugins/verified_symbolic_locs/verified_symbolic_locs.ml` & `verified_equality/verified_equality.ml`: Soundness invariants (`Alarmset.none` + escape-path `sl_remove_bases` completeness; full C-expression key injectivity) verified in `EvaGapAdapterInvariants.v`.

---

## 3. Exact Module Specification for `EvaGapVerified` (`eva-gap-verified/rocq/`)

All modules target Track B (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`), pure ASCII, LF, zero tabs, zero `Admitted`, zero custom axioms (`Print Assumptions` clean), and 0 `Obj.magic` / `assert false` / `==` / mutable refs in extracted OCaml.

| # | Module | Owner | Core Definitions & Theorems |
| :--- | :--- | :--- | :--- |
| 1 | `EvaGapPointerMem.v` | `eva-prover-1` | Pointer/garbled-mix memory (`eg_base`, `eg_addr_val`, `eg_garbled`, `eg_mem`), `eg_base_alignof` (fixing `EG-1`), `eg_final_empty_struct` + `eg_last_valid_offset` (fixing `EG-2`), `eg_convert_abs_addresses` + `eg_remove_abs_addresses` (fixing `EG-3`), canonical small-set `eg_int_set` with `eg_is_complement_under` + `eg_is_scale` + `eg_is_mul` (fixing `EG-4`), and `BitwiseOperator` forward soundness. Lattice laws + concrete address-space concretization soundness. |
| 2 | `EvaGapOffsmValue.v` | `eva-prover-1` | Bitwise offsetmap-as-value (`eg_offsm_val`: `OVTop | OVOffsm`), `forward_unop`, `forward_binop` (`and`/`or`/`xor`/shifts), `forward_cast`, `backward_binop`, `join`, `narrow`, `is_included`, plus `Cvalue x Offsm_value` reduced product (`eg_prod_val`, `strengthen_v`, `strengthen_offsm`, `narrow_any_truth`). Transfer and mutual-reduction soundness theorems. |
| 3 | `EvaGapMthreadExt.v` | `eva-prover-1` | Extended concurrency model: FIFO message queues (`mqueue`), mutex `trylock` (`EBUSY` vs `0`) and `pthread_join` return-pointer & happens-before synchronization (fixing `EG-5`), interrupt masking depth (`__FRAMAC_MTHREAD_LOCK_LEVEL` non-underflow), multi-offset/multi-chunk shared memory interference propagation, and `mt_analysis_fixpoint` monotonicity & convergence stability. |
| 4 | `EvaGapEngineDomains.v` | `eva-prover-1` | Unmodeled Eva engine & domain subsystems: `transfer_specification` (multi-behavior `complete`/`true` narrowing), `function_calls` + `recursion` (`eg_check_spec_requires`, fixing `EG-6`), `signal` abort/cleanup safety, `inout_access` / `transfer_inout` + `inout_domain` (`eg_inout_assign` volatile guard + `eg_inout_overwrite`, fixing `EG-7`), `simple_memory` (`eg_sm_remove` top guard, fixing `EG-8`), `domain_mode` (`eg_mode_pretty`, fixing `EG-9`), `hcexprs` bit-exact key canonicality, `builtins_split`, `builtins_watchpoint`, and `locals_scoping` escaping-local soundness. |
| 5 | `EvaGapPartitionWto.v` | `eva-prover-2` | Partitioning, widening, and CFG automata: `auto_loop_unroll` bound soundness, `split_return` completeness, `path_partitioning_heuristic` + `per_stmt_slevel` trace preservation (union invariance), `basic_analysis` (`basic_access`/`basic_locations` over-approximation), Bourdoncle WTO/SCC structural soundness (every cycle hits a WTO head; component stabilization implies global post-fixpoint), and `widen_visitor` hint monotonicity & stabilization. |
| 6 | `EvaGapGlueReplacements.v` | `eva-prover-2` | Pure, value-delegated Rocq replacements for ALL `24` Section 3B structural OCaml glue fixes from `eva_ext_patch/TCB_AUDIT.md` (Section 4 below): `glue_fix_<N>` + `api_glue_fix_<N>` with concrete behavioral soundness theorem for every single one of the 24 issues (zero `unit -> bool` probes). |
| 7 | `EvaGapAdapterInvariants.v` | `eva-prover-2` | Residual Track 1 adapter trust invariants: (1) `verified_symbolic_locs.ml` `Alarmset.none` soundness (alarm-free substitution preserves concrete semantics when all stored entries satisfy `init=true /\ esc=false`) and escape-path completeness (`sl_remove_bases` on `free` and scope exit leaves zero dangling base dependencies across values and zones); (2) `verified_equality.ml` full C-expression key injectivity across constants, lvals, unary/binary ops, casts, `AddrOf`/`StartOf`, field/index offsets, and canonical tag separation. |
| 8 | `EvaGapFloatField.v` | `eva-prover-2` | Float, Numerors, and Field boundaries: `Rational.of_string` exact decimal + C99 hex-float parser & `0e<huge>` guard (fixing `EG-10`), `NaN`/infinity guards in Numerors, `long double` and `fma` fallback enclosure soundness bridged to Flocq `Binary`/`IEEE754`, and `field_interval.ml` arithmetic soundness (`add`, `sub`, `mul`, `div`, `neg`, `sqrt`, `join`, `narrow`, `is_included`, zero-crossing and `Q.UNDEF` guards). |
| 9 | `NegativeWitnesses.v` | `eva-prover-2` | Formal refutation (`refute_buggy_*`) AND verified-fix specification proof (`fixed_*_satisfies_spec`) for ALL `10` newly confirmed live defects (`EG-1`..`EG-10` / `#430`..`#439`), matching the exact theorem names in Section 2. |
| 10 | `EvaGapApi.v` | `eva-prover-2` | Unified OCaml-extractable `api_*` entry points across Areas 1--4 plus all `24` `api_glue_fix_<N>` functions. |
| 11 | `EvaGapCompCertBridge.v` | `eva-prover-2` | Direct theorems linking `EvaGap_core` to upstream `coq-compcert.3.18` (`compcert.common.Values` `Vptr`/`Vint`/`Vfloat`/`Vsingle`, `compcert.common.Memdata` `Fragment`/`Byte`, `compcert.common.Memory` `Mem.load`/`Mem.store`/`Mem.free`, `compcert.lib.Integers`, `compcert.lib.Floats`) with zero manual CompCert mirrors. |
| 12 | `Extract.v` | `eva-prover-2` | Exhaustive `Print Assumptions` over every `Theorem` across all modules + clean `Extraction "extracted/eva_gap_core_rocq.ml"` using `zarith_shim.ml` (0 `Obj.magic`, 0 `assert false`, 0 `==`, 0 mutable refs). |

---

## 4. Full Mapping of All `24` Section 3B Structural Glue Replacements (`EvaGapGlueReplacements.v`)

Each of the `24` audited structural OCaml glue fixes in [`../dropin-integration/eva_ext_patch/TCB_AUDIT.md`](../dropin-integration/eva_ext_patch/TCB_AUDIT.md) Section 3B is mapped below to a pure, value-delegated Rocq decision/transfer function (`glue_fix_<N>` / `api_glue_fix_<N>`) taking real marshaled inputs (zero `unit -> bool` probes) and accompanied by a behavioral soundness theorem.

| # | Issue | Source Stage | Upstream File & Function | Pure Rocq Function (`EvaGapGlueReplacements.v`) | Real Inputs -> Output & Proved Invariant |
| ---: | :---: | :--- | :--- | :--- | :--- |
| 1 | `#49` | `builtins-mem` | `builtins_memory.ml` (`frama_c_memset_imprecise`) | `glue_fix_49` / `api_glue_fix_49` | `(state_reachable: bool) (extra_oob_bottom: bool) -> bool` (keep `state'` iff `state_reachable = true`, never collapsing reachable state when OOB extra zone is bottom). |
| 2 | `#55` | `builtins-mem` | `builtins_malloc.ml` (`realloc_imprecise_weakest`) | `glue_fix_55` / `api_glue_fix_55` | `(old_bases: list Z) -> bool` (must copy existing source bytes into fresh imprecise allocation whenever `old_bases <> []`). |
| 3 | `#68` | `partitioning` | `trace_partitioning.ml` (`reset_store`), `iterator.ml` (`iterate_element`) | `glue_fix_68` / `api_glue_fix_68` | `(has_incoming: bool) (store_part_len store_idx_len: Z) -> (bool * Z * Z)` (skip reset if `not has_incoming`; on reset clear both partition and index to `0` simultaneously, preserving `part = 0 <-> idx = 0`). |
| 4 | `#69` | `partitioning` | `partitioning_parameters.ml` (`flow_actions_v`) | `glue_fix_69` / `api_glue_fix_69` | `(is_skip: bool) (is_wto_head: bool) (has_loop_annot: bool) (default_limit: Z) -> Z` (preserve finite rationing `default_limit` at WTO loop heads even on `Skip` annotations so widening is never bypassed). |
| 5 | `#70` | `partitioning` | `partitioning_parameters.ml` (`find_next_branches`) | `glue_fix_70` / `api_glue_fix_70` | `(visited: list (Z * Z)) (node: Z * Z) (succs: list (Z * Z)) -> (bool * list (Z * Z))` (cycle-guarded BFS/DFS step: stop if `node` in `visited`, else mark `node` visited and enqueue unvisited successors; guaranteed termination). |
| 6 | `#71` | `partitioning` | `widen_hints_ext.ml` (`widen_hint_terms_of_terms`) | `glue_fix_71` / `api_glue_fix_71` | `(converted: list (option Z)) -> list Z` (filter out `None` non-C logic terms cleanly instead of aborting). |
| 7 | `#72` | `traces` | `traces_domain.ml` (`Loops.is_included`) | `glue_fix_72` / `api_glue_fix_72` | `(edges1 edges2: list (Z * Z)) -> bool` (universal inclusion over ALL outgoing edges of matched nodes, never short-circuiting after the first branch). |
| 8 | `#73` | `traces` | `traces_domain.ml` (`Traces.is_included`) | `glue_fix_73` / `api_glue_fix_73` | `(t1_is_top t2_is_top body_incl: bool) -> bool` (`t2_is_top -> true`; `t1_is_top -> false`; else `body_incl`). |
| 9 | `#74` | `traces` | `traces_domain.ml` (`Loops.is_included`, `join_loops`) | `glue_fix_74` / `api_glue_fix_74` | `(k1 k2: loop_kind) (eps_reachable: bool) -> (bool * bool)` (`UnrollLoop <= OpenLoop` requires `eps_reachable = true`; join of `OpenLoop` and `UnrollLoop` signals preserving unrolled entry path). |
| 10 | `#75` | `traces` | `traces_domain.ml` (`Traces.join`) | `glue_fix_75` / `api_glue_fix_75` | `(orig1 orig2 fresh_id: Z) -> (Z * list (Z * Z))` (if `orig1 = orig2` keep `orig1`; else allocate common root `fresh_id` with epsilon edges `fresh_id -> orig1` and `fresh_id -> orig2`, never raising fatal). |
| 11 | `#77` | `traces` | `traces_domain.ml` (`D.start_call`) | `glue_fix_77` / `api_glue_fix_77` | `(formals: list (Z * Z)) -> list (Z * Z * Z)` (emit temp-binding before scope entry so recursive formal evaluation reads caller bindings before shadowing). |
| 12 | `#78` | `traces` | `traces_domain.ml` (`Traces.copy_edges`) | `glue_fix_78` / `api_glue_fix_78` | `(start_old start_new: Z) (edges: list (Z * Z)) -> list (Z * Z)` (seed node-copy map with `(start_old, start_new)` before edge traversal so empty-exit loops never miss `start_old`). |
| 13 | `#79` | `traces` | `traces_domain.ml` (`widen`, `enter_loop`, `incr_loop_counter`, `leave_loop`) | `glue_fix_79` / `api_glue_fix_79` | `(state_is_top: bool) (loop_depth: Z) (op: trace_loop_op) -> (bool * Z)` (preserve `Top` across all loop transfer ops and guard `Base` stack underflow cleanly). |
| 14 | `#83` | `logic-eval` | `eval_terms.ml` (`reduce_by_predicate` on `false, Pexists`) | `glue_fix_83` / `api_glue_fix_83` | `(positive: bool) (is_exists: bool) -> bool` (return `false` = do NOT reduce by positive body when `positive = false /\ is_exists = true`). |
| 15 | `#87` | `logic-eval` | `eval_terms.ml` (`is_noop_cast`, `pass_logic_cast`) | `glue_fix_87` / `api_glue_fix_87` | `(dst_is_bool: bool) (src_bits dst_bits: Z) (src_signed dst_signed: bool) -> bool` (always `false` when `dst_is_bool = true`, forcing `{0,1}` normalization). |
| 16 | `#88` | `logic-eval` | `eval_terms.ml` (`Tblock_length`) | `glue_fix_88` / `api_glue_fix_88` | `(is_block_length: bool) -> etype_tag` (return `ETLinteger` for `\block_length`, never `ETCtype`). |
| 17 | `#90` | `logic-eval` | `eval_terms.ml` (`eval_term_as_exact_locs` on `TCast (true, Lreal, _)`) | `glue_fix_90` / `api_glue_fix_90` | `(src_is_int: bool) (dst_is_real: bool) -> bool` (disallow narrowing an integer logic variable directly with a real/float interval). |
| 18 | `#94` | `logic-eval` | `eval_terms.ml` (`Tcomprehension`) | `glue_fix_94` / `api_glue_fix_94` | `(pred_may_be_false: bool) (under_nonempty: bool) -> (bool * bool)` (for `Tcomprehension` with filter predicate that may be false, force `(under_nonempty = false, may_be_empty = true)`). |
| 19 | `#95` | `mthread` | `mt_register.ml` (`Make.update`) | `glue_fix_95` / `api_glue_fix_95` | `(target_count: Z) (is_weak: bool) -> bool` (return `true` = weak join update whenever `target_count > 1 \/ is_weak = true`). |
| 20 | `#96` | `mthread` | `mt_domain.ml` (`finalize_call`), `mt_analysis_hooks.ml` (`aux_mutex`) | `glue_fix_96` / `api_glue_fix_96` | `(unlock_ok: bool) (exact_target: bool) (prev_state: mtx_state) -> mtx_state` (on unlock error or imprecise target, weaken to `MaybeLocked` rather than retaining `Locked`). |
| 21 | `#100` | `mthread` | `eva_ext_mthread.ml`, `interferences.ml`, `mt_shared_vars.ml` | `glue_fix_100` / `api_glue_fix_100` | `(is_null is_fun is_ro: bool) -> bool` (keep every writable non-null non-function base -- including address-taken stack locals -- in shared-memory interference tracking). |
| 22 | `#101` | `mthread` | `engine_sig.ml`, `interferences.ml`, `transfer_stmt.ml` | `glue_fix_101` / `api_glue_fix_101` | `(is_sync_point: bool) (active_domains: list Z) -> list Z` (at mutex unlock / thread sync points, return all active domain IDs for interference injection, not only Cvalue). |
| 23 | `#103` | `mthread` | `mt_analysis_hooks.ml` (`hook_thread_creation`, `hook_thread_start_suspend`) | `glue_fix_103` / `api_glue_fix_103` | `(targets: list Z) -> list Z` (propagate thread creation/start/suspend across EVERY candidate target in an imprecise set, never dropping multi-target sets). |
| 24 | `#124` | `logic-eval-ext` | `transfer_logic.ml` (`emit_postcond_status`) | `glue_fix_124` / `api_glue_fix_124` | `(is_use_spec: bool) (assumes_verified: bool) (raw_valid: bool) -> prop_emit_status` (under `use-spec` with unverified callee assumptions, never emit hypothesis-free `Valid`; emit `ValidUnderHyp` or `DontKnow`). |
