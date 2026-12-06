# Frama-C Formal Verification of Abstract Domains

Machine-checked formal verification of core abstract domains from [Frama-C](https://frama-c.com/) Eva (`Ival_core`, `Fval_core`, `Offsetmap_core`, `Cvalue_core`, the relational `Octagons_core`, and the whole-program memory layer `Model_core`, modeled on Frama-C `34.0~beta`), with native OCaml `5.5` extraction, direct upstream CompCert `3.18` C99 semantics bridges (zero manual CompCert mirrors across all six domains, including a multi-block `Mem.mem` bridge for `Model_core`), end-to-end `Cvalue_core` + `Offsetmap_core` composition and `Model_core` composition on all four value-level theories, formal refutations of real Frama-C `34.0~beta` bugs, live differential validation against `Frama_c_kernel` + `Eva`, and real compiled C99 (`gcc` and `clang`) ground-truth oracles. A seventh, capstone stage, `Engine_core`, composes the value and memory theories into the interpreter core of Eva (`Alarmset`, expression evaluation, statement transfer and the loop fixpoint solver) and proves it sound against upstream CompCert `3.18` `Clight` and `ClightBigstep`. An eighth stage, `Gauges_core`, models the relational "gauges" domain of Eva (affine relations between variables and loop iteration counters), proves its lattice, loop-lifecycle and transfer operations sound, and bridges a loop-free and counted-loop fragment to `ClightBigstep`.

---

## What We Are Doing

This repository is an incremental, end-to-end formal verification initiative targeting the mathematical heart of **Frama-C Eva**, an industrial abstract-interpretation static analyzer for C.

Rather than rewriting Frama-C all at once or modifying its source tree prematurely, we extract and formally verify standalone, drop-in-shaped prototypes of its core abstract domains one layer at a time:

1. **`Ival_core`** ([`./ival-verified/README.md`](./ival-verified/README.md)) — Integer congruence intervals (`[min .. max], rem % modu`), covering 32 operations across constructors, lattice operations, forward arithmetic, two's-complement casts, comparisons, backward transfer functions, bitwise operations, shifts, and bit extraction.
2. **`Fval_core`** ([`./fval-verified/README.md`](./fval-verified/README.md)) — IEEE-754 floating-point intervals for `binary32` (`Single`) and `binary64` (`Double`), covering 45 operations across signed zeros (`-0.0 < +0.0`), subnormals, `+/-inf`, `NaN`, arithmetic, integral rounding, comparisons, backward transfer functions, and float/integer casts.
3. **`Offsetmap_core`** ([`./offsetmap-verified/README.md`](./offsetmap-verified/README.md)) — Bit-level periodic memory-slice abstract domain (`Int_Intervals`, `Tr_offset`, `V_Or_Uninitialized`, and `Offsetmap` / `Cvalue.V_Offsetmap`), covering 66 operations across both little-endian and big-endian layouts: validity trimming, bit-level extraction/shifting/merging, lattice & reinterpretation narrowing, strong/weak/under-approximated updates, and slice copy/paste.
4. **`Cvalue_core`** ([`./cvalue-verified/README.md`](./cvalue-verified/README.md)) — Unified integer/float/pointer abstract value domain (`Int_set`, unified `Ival`, `Addresses.Bytes`, `Cvalue.V`, `Cvalue_forward`, and `Cvalue_backward`), covering 106 operations including IEEE-754 bit-level reinterpretation, inverse float/int casts, pointer arithmetic and comparisons, alarm guards, forward/backward transfer functions, direct upstream CompCert `3.18` `Values` bridge, and end-to-end composition with `Offsetmap_core`.
5. **`Octagons_core`** ([`./octagons-verified/README.md`](./octagons-verified/README.md)) — Relational octagon abstract domain (`Octagons`, `src/plugins/eva/domains/octagons.ml`) over integer congruence intervals and IEEE-754 `binary64` intervals, covering 57 operations across canonical variable pairs, scalar `oct_val` and relational `diamond` lattices, sparse octagon state with transitive saturation and dependency-tracked invalidation, forward evaluation (including `!=`), backward guards, and assignment transfer functions.
6. **`Model_core`** ([`./model-verified/README.md`](./model-verified/README.md)) - Whole-program abstract memory layer (`Memory_zone` / `Locations.Zone`, `Addresses.Bits` + `Locations`, `Lmap_bitwise`, generic `Lmap` and `Cvalue.Model`), covering 116 operations across base sets and zones, bit/byte addresses and validity offsets, locations and overlap tests, generic bitwise maps over an explicit semilattice, and memory states (join/widen/narrow/merge, reads, strong/weak writes, `copy_offsetmap`/`paste_offsetmap`), composed on `IvalVerified`, `FvalVerified`, `OffsetmapVerified` and `CvalueVerified` and bridged to upstream CompCert `3.18` multi-block `Mem.mem`.
7. **`Engine_core`** ([`./engine-verified/README.md`](./engine-verified/README.md)) - Capstone: the interpreter core of Eva (`Alarmset`, forward evaluation of expressions and lvalues with backward reduction on conditions, the statement transfer functions of `Cvalue_transfer`, and the widening / narrowing fixpoint iteration for loops), covering 64 operations over a mini-AST translated to Clight, composed on `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified` and `ModelVerified`, and proved sound against upstream CompCert `3.18` `Clight.eval_expr`, `Clight.eval_lvalue` and `ClightBigstep.exec_stmt` for terminating executions without undefined behaviour.
8. **`Gauges_core`** ([`./gauges-verified/README.md`](./gauges-verified/README.md)) - The Eva "gauges" domain (`src/plugins/eva/domains/gauges/gauges_domain.ml`): bounds, base-plus-interval values, gauges that are affine in the iteration counters of the enclosing loops, and states with their loop stack, covering 92 exported operations (join, inclusion, widening, narrowing, `enter_loop` / `inc` / `leave_loop`, expression translation, assignment, `assume`, `backward_loop`, call entry; 6 of the 92 are faithful `_upstream` transcriptions kept for differential testing, not verified operations), composed on `IvalVerified` and `CvalueVerified`, with an upstream CompCert `3.18` `Clight` / `ClightBigstep` bridge for integer temporaries and counted loops.

Together, the six domains export **422 verified operations** backed by **2,916 machine-checked Rocq statements** (`294` + `433` + `471` + `637` + `386` + `695`, Track B only), with zero `Admitted` and zero custom axioms. `Engine_core` adds **64 operations** and its own proof suite (`159` Theorems + `443` Lemmas in its seven core proof files, plus its negative witnesses; totals in [`./engine-verified/rocq/rocq_report.json`](./engine-verified/rocq/rocq_report.json)), with zero `Admitted` and zero axioms of its own; its theorems over `ClightBigstep.exec_stmt` additionally depend on the two parameters CompCert `3.18` itself declares in `Events`. `Gauges_core` adds **92 exported operations** and `332` Theorems + `240` Lemmas (`572` statements, negative witnesses included; [`./gauges-verified/rocq/rocq_report.json`](./gauges-verified/rocq/rocq_report.json)), with zero `Admitted` and zero axioms of its own: `305` theorems are closed, `10` depend only on the 4 standard `Stdlib.Reals` axioms, and `17` additionally on the same two `Events` parameters.

Each verified domain is proved sound in a proof assistant, compiled to native OCaml `5.5.2`, cross-checked against live Frama-C `34.0~beta` on tens of thousands of inputs, and validated against concrete C99 programs compiled with both `gcc` and `clang`.

---

## Why This Initiative Matters

Static analyzers like Frama-C Eva are used on safety- and security-critical C software (aerospace, nuclear, automotive, embedded systems) to prove the absence of runtime errors and undefined behavior. An analyzer's guarantees are only as trustworthy as its abstract domains:

- **Soundness bugs are silent and dangerous.** If an abstract transfer function drops even one reachable concrete value (for example, omitting `-1` from a backward multiplication result, returning `Bottom` for a valid `%` remainder, or dropping `+/-inf` during a `double -> float` backward cast), the analyzer can falsely declare an unsafe C program safe.
- **Edge cases are too subtle for tests alone.** C99 integer division/remainder semantics, unbounded two's-complement bitwise operations, backward narrowing around zero, IEEE-754 directed rounding, signed zeros, subnormals, and `NaN`/`+/-inf` interactions create corner cases that routinely slip past hand-written unit tests and code reviews.
- **Crashing domains break analysis pipelines.** Ill-formed interval bounds (such as producing `-nan` when subtracting `-inf` from `-inf` inside backward floating-point addition) can abort an entire analysis run with fatal internal errors.

### Concrete Payoff Already Demonstrated

Across all six verified domains, formal specification and differential verification uncovered, formally refuted, and fixed **33 real defects in Frama-C `34.0~beta`** (17 soundness bugs, 10 fatal crashes, and 6 precision defects). Every defect below is reproduced live in the corresponding domain's `diff/diff_report.json` and refuted by a negative-witness theorem in its `rocq/NegativeWitnesses.v` (or Cameleer counterpart):

| Domain | Frama-C `34.0~beta` Defect | Failure Class | Concrete Witness | Frama-C `34.0~beta` Behavior | Verified Behavior |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `Ival_core` | `Int_interval.complement_under` | Soundness (unclamped bounds) | `complement_under 0 255 {-2}` | Returns `[-1..255]` (`-1 < 0`, outside target range) | Returns `[0..255]` |
| `Ival_core` | `Int_interval.c_rem` | Soundness (checks only `max2 = 0`) | `c_rem [1..10] [-10..0]` | Returns `Bottom` (misses `1 % (-3) = 1`) | Returns `[0..9]` |
| `Ival_core` | `Ival.backward_mult_int_left` | Soundness (wrong sign when `right` straddles `0`) | `backward_mult_int_left right=[-10..10] result=[1..10]` | Returns `Some [0..10]` (drops `x = -1` since `(-1)*(-1)=1`) | Returns `Some [-10..10]` |
| `Fval_core` | `Float_interval.backward_cast` (`Double -> Single`) | Soundness (drops `+/-inf`) | `backward_cast Double->Single [-inf..+inf]` | Returns `[-DBL_MAX..+DBL_MAX]` (drops `-inf` and `+inf`) | Returns `[-inf..+inf]` |
| `Fval_core` | `Float_interval.backward_add` | Fatal crash (`NaN` bound) | `left={-inf}`, `right=[1..2]`, `result=[-DBL_MAX..1]` | Crashes with `AbortFatal: Invalid bounds: -nan .. inf` | Returns `Bottom` cleanly |
| `Fval_core` | `Float_interval.backward_sub` | Fatal crash (`NaN` bound via negated `backward_add`) | `left=[1..2]`, `right={+inf}`, `result=[-DBL_MAX..1]` | Crashes with `AbortFatal: Invalid bounds: -nan .. inf` | Returns `Bottom` cleanly |
| `Offsetmap_core` | `V_Offsetmap.paste_slice` (`offsetmap.ml:2022-2023`, `2019`) | Fatal crash (`Error_Bottom`) + `Invalid`/`size=0` mismatch | `paste_slice ~validity:(Known(0,31)) ~offsets:Ival.bottom` | Crashes with unhandled `Abstract_interp.Error_Bottom` (and returns `` `Value dst `` on `Invalid`/`size=0`) | Returns `Bottom` cleanly |
| `Offsetmap_core` | `V_Offsetmap.update_under` (`offsetmap.ml:1795, 1878-1889`) | Soundness (over-approximates on `Tr_offset.Overlap`) | `update_under ~validity:(Known(0,71)) ~offsets:[0..64]0%4 ~size:8 {1} dst` | Overwrites `[0..71]` with topified `[--..--]` (`Top_int`) | Leaves `dst` unchanged (`{0}`) |
| `Offsetmap_core` | `V_Or_Uninitialized.widen` (`cvalue.ml:714-715`) | Soundness (drops `t1` `uninit`/`esc` flags) | `widen (C_uninit_noesc {0}) (C_init_noesc {1})` | Returns `C_init_noesc {1}` (`is_included t1 w = false`) | Returns `uninit_noesc([0..--]0%1)` |
| `Offsetmap_core` | `V_Offsetmap.add` / `update_itv_with_rem` (`offsetmap.ml:1666, 1683`) | Soundness (off-by-one + weak isotropic shortcut) | 16-bit map `[4..11]->{255}`, weak write 8-bit `{0}` over `[0..15]` | Returns `{0; 255}` at offset `4` (drops concrete `240 = 0xF0`) | Topifies to `init_noesc(Top)` |
| `Cvalue_core` | `Int_val.forward_comp` (`int_val.ml:549`) | Precision (`intersects i2 i2` instead of `intersects i1 i2`) | `Req`/`Rneq` on disjoint `[0..20],0%2` and `[1..21],1%2` | `Req=Unknown, Rneq=Unknown` | `Req=False, Rneq=True` |
| `Cvalue_core` | `Ival.narrow` (`ival.ml`) | Soundness (lattice violation on signed zero) | `Ival.narrow {0} {-0.0}` | Returns `{-0.}` (violates `is_included (narrow a b) a`) | Returns `Bottom` |
| `Cvalue_core` | `Cvalue_forward.assume_pointer` (`cvalue_forward.ml`) | Soundness (spurious `NULL` collapse) | `assume_pointer({1.0})` (`0x3f800000`) | Returns `Unknown({0})` | Returns `TFalse` |
| `Cvalue_core` | `Ival.cast_int_to_float_inverse` (`ival.ml:260`) | Fatal crash (`Assert_failure`) | Integer `Ival.Set {5}` | Crashes with `Assert_failure` at `ival.ml:260` | Returns `None` |
| `Cvalue_core` | `Cvalue.V.merge_distinct_bits` (`ival.ml:424`) | Fatal crash (`Assert_failure`, type-punned float) | Merge `Ival.Float ({1.0})` with an integer | Crashes with `Assert_failure` at `ival.ml:424` | Returns `CVTop({},org=0)` |
| `Cvalue_core` | `Cvalue.V.cast_int_to_int` (`ival.ml:512`) | Fatal crash (`Assert_failure`, type-punned float) | `cast_int_to_int ~size:8 ~signed:false` on `Ival.Float ({1.0})` | Crashes with `Assert_failure` at `ival.ml:512` | Returns `{b0:[0..255],0%1}` |
| `Cvalue_core` | `Cvalue_forward.forward_binop_int` (`ival.ml:424`) | Fatal crash (`Assert_failure`, type-punned float) | `PlusA`/`MinusA`/`Div` on `Ival.Float ({1.0})` | Crashes with `Assert_failure` at `ival.ml:424` | Returns `CVTop({},org=0)` |
| `Cvalue_core` | `Cvalue_backward.backward_binop` (`cvalue_backward.ml:351`) | Fatal crash (`Assert_failure`, type-punned float) | `Eq`/`Ne`/`Lt`/`Le` with `Ival.Float` `res_value` | Crashes with `Assert_failure` at `cvalue_backward.ml:351` | Returns unreduced operands `Some({b0:[0..10],0%1}, {b0:[0..10],0%1})` |
| `Cvalue_core` | `Ival.widen` (`ival.ml:140`) | Fatal crash (`Assert_failure`, `14` sweep cases) | `widen([--..--],0%1, F32([1..1]))` | Crashes with `Assert_failure` at `ival.ml:140` | Returns `None` cleanly |
| `Octagons_core` | `assign_variable` (`octagons.ml:1745-1755`, `bug_octagon_self_indirect_sub_delta`) | Soundness (`sub_delta` before indirect-dependency check) | `a[a[0]] = a[a[0]] + 1` with `a = [0, 2, 0, 0]` | `0` alarms, `diff in {1}`, `check(diff==1)` VALID (concrete `diff == 2`) | Returns `Top` (contains `diff == 2`) |
| `Octagons_core` | `Rewriting.make_octagons` (`octagons.ml:446-449`, `bug_octagon_minuspp_unscaled`) | Soundness (`MinusPP` not scaled by `sizeof`) | `int *` pointers with `p - q == 1` | `0` alarms, reachable branch `(i==5, j==4)` marked dead, `check(reached==0)` VALID | Keeps `(p = 20, q = 16)` reachable and sound |
| `Octagons_core` | `Rewriting.evaluate_through_octagons` (`octagons.ml:520-529`, `bug_octagon_eval_ne_missing`) | Precision (`Ne` omitted) | `x != y` with `y = x + 1` | `ne in {0; 1}`, `check(ne==1)` unknown | Returns `OTrue` |
| `Model_core` | `Lmap.add_binding` (`lmap.ml:131-166`, `bug_lmap_add_binding_exact_multibase`) | Soundness (`~exact:true` kept on imprecise locations) | Write `5` at `{g32+0, l32+0}`, then read `l32` (concretely `1`) | `read l32 = {5}` | `read l32 = [1..5],0%1` |
| `Model_core` | `Locations.overlaps ~partial:true` (`addresses.ml:292`, `bug_locations_overlaps_partial_prefix`) | Soundness (sizes ignored) | Bits `0..7` vs bits `0..15` of `g32` | `false` (`5` sweep failures + `489` C99 `alias_check` failures) | `true` |
| `Model_core` | `Lmap.merge` (`lmap.ml:703-705`, `bug_lmap_merge_into_top`) | Soundness (`merge ~into:Top t` returns `t`) | `merge ~into:top empty_map` | Returns `empty_map` (`is_top=false`) | Returns `Top` |
| `Model_core` | `Lmap.paste_offsetmap` (`lmap.ml:496-506`, `bug_lmap_paste_size0_garbled_dst`) | Soundness (0-bit paste kills the state) | Paste a 0-bit offsetmap through garbled `Top({g32, g64})` | `reachable after paste = false` | State unchanged |
| `Model_core` | `Lmap_bitwise.is_included` (`lmap_bitwise.ml:323-331`, `bug_lmap_bitwise_is_included_fast_path`) | Soundness (fast path skips right-only bases) | `default = true`: `is_included empty {g32 = false}` | `true` (`24` sweep failures) | `false` |
| `Model_core` | `Lmap_bitwise.add_binding_loc` (`lmap_bitwise.ml:269-277`, `bug_lmap_bitwise_add_binding_loc_exact_imprecise`) | Soundness (strong write through imprecise locations) | Write `false` at `g64` bit offsets `{0, 32}` (8 bits) from all-`true` | `g64 bit0=false bit32=false` | Both bits stay `true` |
| `Model_core` | `Base.offset_for_validity ~bitfield:false` (`base.ml:358` -> `int_val.ml:77`, `bug_base_offset_for_validity_bitfield_false`) | Fatal crash (`Assert_failure`) | `Locations.valid_part ~bitfield:false` on validity `Known(1,6)`, 1-bit read | Crashes with `Assert_failure` at `int_val.ml:77` | Returns `ABBot/1` |
| `Model_core` | `Memory_zone.of_bases` (`memory_zone.ml:72`, `bug_memory_zone_of_bases_extra_bit`) | Precision (inclusive end bound) | `of_bases {g32}` (32-bit base) | `{b2:[0..32]}` | `{b2:[0..31]}` |
| `Model_core` | `Lmap_bitwise.find` / `add_binding` (`lmap_bitwise.ml:289`, `:265`, `bug_lmap_bitwise_bottom_top_zone`) | Precision (Bottom becomes reachable) | `find bottom Memory_zone.top` | Returns `true` (and `add_binding` returns Top) | Returns Bottom |
| `Model_core` | `Lmap.paste_offsetmap` (`lmap.ml:468-494`, `bug_lmap_paste_all_invalid_unchanged`) | Precision (`had_non_bottom` set too early) | Paste at `g32 + 800` bits only | State unchanged (while `add_binding` returns Bottom) | Returns Bottom |
| `Model_core` | `Lmap.add_binding` on an `Empty` base (`lmap.ml:131-166`, `bug_lmap_write_empty_base`) | Precision (write with no valid target) | Write 8 bits into a base of validity `Empty` | `reachable=true` | Returns Bottom |

The `int_val.ml:549` precision defect was first surfaced by differential comparison on `Ival_core` (`264` `forward_comp` cases where both verified tracks are strictly tighter) and is formally refuted in `Cvalue_core`'s unified `Ival` layer.

`Model_core`'s differential catalog also records 3 documented design assumptions (`Cvalue.Model` treating a missing variable base as Bottom in `join`/`is_included`, `Lmap.narrow` cutting allocated bases to Bottom, and the weaker `Bits.to_bytes_under` contract) and 4 documented precondition assertions (`Lmap.widen`, `reduce_*_binding` on imprecise locations, `Lmap_bitwise` with an explicitly bound invalid base, `replace_base` across base sizes). These are not counted as defects above; see [`./model-verified/README.md`](./model-verified/README.md).

`Engine_core`'s differential probe catalogs 2 further live Frama-C `34.0~beta` defects, kept out of the count and the table above because they are of a different kind: the first lies in the kernel's property-status store, which `Engine_core` does not model (its negative witness is an abstract model of the likely cause), and the second is a non-canonical result at the `Alarmset` API level on which no analysis of the probe was found to depend (its negative witness is refuted against the specification that the verified `as_combine` satisfies):

| Domain | Frama-C `34.0~beta` Defect | Failure Class | Concrete Witness | Frama-C `34.0~beta` Behavior | Verified Behavior |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `Engine_core` | Kernel property statuses after a tuning-parameter round trip (`bug_stale_status_after_tuning_revert`; likely cause in `property_status.ml` / `emitter.ml` identified by source reading only, not confirmed by a patch) | Soundness (stale "valid, but unreachable" status) | `frama-c -eva -main m1 repro_stale_status.c -then -eva-slevel 40 -then -eva-slevel 0 -then -main m2 -then -report` | `Assertions 1 valid 0 unknown 0 invalid 1 total` although the last analysis logs "assertion got status unknown" and the assertion fails concretely | Not applicable: `api_analyze` is a pure function and keeps no property status between analyses |
| `Engine_core` | `Alarmset.combine` (`alarmset.ml:124-128`, `bug_alarmset_combine_noncanonical`) | Precision (non-canonical result, API level) | `combine (set a True all) none` | `Just {{ Division_by_zero(0) -> valid }}`, `is_empty = false`, `equal none = false` (`212` sweep results) | `Just {}`, `api_as_is_empty = true` |

Its catalog also records 4 design assumptions, 2 documented preconditions and 3 rejected candidates; see [`./engine-verified/README.md`](./engine-verified/README.md). Per [`./AGENTS.md`](./AGENTS.md), these findings are listed for later upstream packaging and no upstream report is created in this repository.

`Gauges_core`'s differential probe catalogs 2 further live Frama-C `34.0~beta` defects of the gauges domain, also kept out of the count and the first table. Both are reproduced by a C program in [`./gauges-verified/diff/diff_report.json`](./gauges-verified/diff/diff_report.json) and refuted by negative witnesses on a faithful transcription of the upstream code. The second one has category `soundness_outside_iso_c`: its reproducer performs arithmetic on a pointer built from an absolute address, which is undefined behaviour in ISO C (the sanitizer build reports it), so it is a defect only with respect to Eva's own wrapping semantics for absolute addresses:

| Domain | Frama-C `34.0~beta` Defect | Failure Class | Concrete Witness | Frama-C `34.0~beta` Behavior | Verified Behavior |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `Gauges_core` | `fits_in_type` on pointer values, with the `CastE` case and `extract_lval` (`gauges_domain.ml:1031-1051`, `992-993`, `1241-1253`; `bug_gauges_pointer_narrow_cast`) | Soundness (a pointer cast to a narrower integer keeps its gauge) | `e = (unsigned char)(uintptr_t)p; u = e; if (u == (uintptr_t)p) ... else ...` with `p = a + 3` | With `-eva-domains gauges`: `0` alarms and the `else` branch, which the compiled program takes, is dead | The cast yields an unknown integer; both branches stay reachable |
| `Gauges_core` | Overflow shortcut of `fits_in_type` with `PlusPI` / `MinusPI` (`gauges_domain.ml:1035-1039`, `1011-1014`; `bug_gauges_absolute_pointer_wrap`) | Soundness outside ISO C (`soundness_outside_iso_c`) | `char *p = (char *)16;` decremented `300` times, then `(uintptr_t)p > 100` | With `-eva-domains gauges -warn-unsigned-overflow`: `0` alarms and every program point after the loop is dead | Absolute-address arithmetic wraps at pointer width; all points stay reachable |

Its Rocq catalog also records 5 design-level findings and 3 documented preconditions on the model (never live defects), and the probe records 8 rejected candidates; see [`./gauges-verified/README.md`](./gauges-verified/README.md). No upstream report is created in this repository for them either.

---

## How It Works: Four-Layer Verification Architecture

A formal proof alone does not eliminate every risk: a specification can accidentally misstate C99 semantics, a vacuous contract can pass without checking anything meaningful, or an OCaml extraction shim can disagree with the mathematical model. To close those gaps, every domain goes through four complementary verification layers:

```text
  [1. Formal Domain Proofs]      wf (invariants) + gamma (concretization soundness)
              |                  proved offline in Rocq 9.2 (+ Cameleer/Why3 on Ival_core)
              v
  [2. Negative Witnesses]        Encode buggy Frama-C 34.0~beta logic and formally prove
              |                  it CANNOT satisfy the spec (guards against vacuous specs)
              v
  [3. CompCert 3.18 C99 Bridge]  Link abstract domain theorems directly to upstream CompCert 3.18
              |                  compcert.{lib,common}.{Integers,Floats,Values,Memdata,Memory}
              v
  [4. Extraction + Live Diff     Extract to native OCaml 5.5 + audited shims ->
      + C99 gcc/clang Oracle]    compare live vs. Frama-C 34.0~beta kernel and 4-way
                                 bit-exact gcc/clang (-O2/-O0) C99 concrete executions
```

### Layer 1: Concretization-Only Formal Soundness Proofs

For each abstract type, we define two predicates:
- **Well-formedness (`wf`)** — canonical representation invariants (for `Ival_core`: `modu > 0`, `0 <= rem < modu`, bounds aligned to `rem % modu`, `min <= max`; for `Fval_core`: non-`NaN` bounds with `lo <= hi` under the total order `-inf < ... < -0.0 < +0.0 < ... < +inf`).
- **Concretization (`gamma`)** — the exact set of concrete integers or IEEE-754 floats represented by an abstract value.

Every exported operation is proved to preserve `wf` and satisfy its soundness theorem (over-approximation for forward/lattice/backward operators, under-approximation for `complement_under`), with zero `Admitted` lemmas and automated `Print Assumptions` audits.

### Layer 2: Formal Negative Witnesses

To prove that our specifications are genuinely strong enough to catch real bugs (and not trivially satisfied), we encode the exact faulty Frama-C `34.0~beta` algorithms and prove formally that they violate our specifications (`~ sound_...` in Rocq, and verified rejection across Alt-Ergo, CVC5, and Z3 in Cameleer).

### Layer 3: Upstream CompCert `3.18` C99 Semantics Bridges

Soundness against hand-written arithmetic definitions still leaves specification risk: does our formalization match ISO C99? To anchor the specifications with zero manual mirrors, we link all six domains directly against upstream `coq-compcert.3.18`'s `compcert.lib.Integers` (`Byte`, `Short := Integers.Make(Wordsize_16)`, `Int`, `Int64`), `compcert.lib.Floats` + `compcert.lib.IEEE754_extra` (`Float32`, `Float`), `compcert.common.Values` (`Vint`, `Vlong`, `Vsingle`, `Vfloat`, `Vptr`), and `compcert.common.Memdata` + `compcert.common.Memory` (`Mem.alloc`, `Mem.store`, `Mem.load`, `Mem.loadbytes`, `Mem.storebytes`; for `Model_core`, a multi-block `Mem.mem` bridge over `Mem.alloc`, `Mem.free`, `Mem.store`, `Mem.load`, `Mem.loadbytes`, `Mem.storebytes`, `Mem.perm`, `Mem.range_perm` and `Mem.valid_access`, big- and little-endian), proving end-to-end bridge theorems with explicit ISO C99 undefined-behavior preconditions (division by zero, `INT_MIN / -1`, out-of-range shift counts, out-of-range float-to-integer conversions, and valid memory accesses). `Engine_core` goes one level up and links against `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`: its expression theorems are stated over `Clight.eval_expr` / `Clight.eval_lvalue`, and its statement theorems over `ClightBigstep.exec_stmt` (containment for terminating executions without undefined behaviour, plus expression-level and assignment-level progress when no alarm is raised). `Gauges_core` links against the same `Clight` / `ClightBigstep` modules for a narrower fragment: integer temporaries, `+`, `-`, `*`, unary minus and integer casts at 32 and 64 bits, `Sset`, sequences, conditionals and counted `Sloop` loops, for terminating executions only.

### Layer 4: Native OCaml Extraction, Live Frama-C Diff, and C99 `gcc`/`clang` Oracle

We extract the verified Rocq code to pure OCaml `5.5.2` (zero `Obj.magic`, zero `assert false`, zero physical equality `==`, zero mutable references), compile it alongside small audited shims (`zarith_shim.ml`, `float_shim.ml`, `float_shim_stubs.c`), and run two automated runtime checks inside a Frama-C `34.0~beta` container:
- **Live differential probe:** Links the verified domain side-by-side with `Frama_c_kernel` and sweeps deterministic edge cases plus seeded random inputs across every exported operation, checking well-formedness, soundness, crash freedom, and relative precision.
- **Four-way C99 hardware ground-truth oracle:** Compiles a UB-free C99 test harness four ways (`gcc -O2`, `gcc -O0`, `clang -O2`, `clang -O0` with `-std=c99 -Wall -Wextra -Werror`), verifies bit-for-bit agreement across all four binaries, and checks that every concrete result is contained in the verified abstract domain outputs (on both singletons and enclosing abstract intervals).

### Why We Evaluated Cameleer vs. Rocq on `Ival_core` and Standardized on Rocq

For `Ival_core`, we deliberately implemented the exact same 32-operation signature on two independent verification tracks to measure real-world engineering trade-offs (full report in [`./ival-verified/COMPARISON.md`](./ival-verified/COMPARISON.md)):

- **Track A (Cameleer + GOSPEL + Why3 SMT):** Verifies annotated OCaml source directly without extraction. It succeeded on all 32 ops (`245/245` goals, `1,643/1,643` split VCs), but required `18` mathematical axioms in [`./ival-verified/cameleer/z_spec.mli`](./ival-verified/cameleer/z_spec.mli) (especially for two's-complement bitwise reasoning over unbounded integers) and took `638.0s` to verify.
- **Track B (Rocq `9.2.0` + OCaml/Zarith Extraction):** Proved all 32 ops plus 59 upstream CompCert `3.18` bridge theorems with **0 axioms** (using constructive `Z.testbit` proofs), achieved tighter bitwise/shift precision than Track A on `747` cases, and verified cleanly from scratch in **`29.0s`** (**22x faster**).

Based on that empirical result—and because floating-point verification directly benefits from Flocq `4.2.2` and upstream CompCert `3.18` `Floats` in Rocq—we standardized on **Track B (Rocq `9.2.0`)** for `Fval_core` and subsequent domains.

---

## Current Status: Verified Domains

| Domain | Directory | Prover Stack | Exported Ops | Proved Statements | CompCert Bridge | Bugs Refuted & Fixed | Live Frama-C Diff | C99 `gcc`/`clang` Oracle |
| :--- | :--- | :--- | ---: | ---: | :--- | ---: | :--- | :--- |
| **`Ival_core`** (Integer congruence intervals) | [`./ival-verified/`](./ival-verified/README.md) | Cameleer + Why3 (Track A) & Rocq `9.2.0` (Track B) | 32 | `245` goals / `1,643` VCs (Track A); `294` statements, `0` axioms (Track B) | `59` theorems across 8/16/32/64 bits (upstream CompCert `3.18` `Integers`) | 3 (`complement_under`, `c_rem`, `backward_mult_int_left`) | `20,641` cases, `0` failures (`243` Frama-C unsound) | `44,679` records, `110,746` checks/track, `0` failures |
| **`Fval_core`** (IEEE-754 `binary32`/`binary64` intervals) | [`./fval-verified/`](./fval-verified/README.md) | Rocq `9.2.0` + Flocq `4.2.2` | 45 | `433` statements (`201` Theorems + `232` Lemmas), `0` custom axioms | `48` theorems + `49` lemmas across `Float32` & `Float` (upstream CompCert `3.18` `Floats`) | 3 (`backward_cast`, `backward_add`, `backward_sub`) | `20,537` cases, `0` failures (`9` Frama-C unsound, `30` crashes) | `33,877` records, `119,644` checks, `0` failures |
| **`Offsetmap_core`** (Bit-level periodic memory slices) | [`./offsetmap-verified/`](./offsetmap-verified/README.md) | Rocq `9.2.0` | 66 | `471` statements (`181` Theorems + `290` Lemmas), `0` custom axioms (`174/181` closed) | `26` theorems + `41` lemmas across 7 chunks, LE & BE (upstream CompCert `3.18` `Memdata`/`Memory`) | 4 (`paste_slice_bottom`, `update_under_overlap`, `v_or_uninit_widen`, `update_itv_isotropic`) | `11,534` cases, `0` failures (`220` Frama-C unsound, `9` crashes) | `7,671` records, `37,948` checks, `0` failures |
| **`Cvalue_core`** (Unified `Ival`, `Cvalue.V`, `Cvalue_forward`/`backward`) | [`./cvalue-verified/`](./cvalue-verified/README.md) | Rocq `9.2.0` + Flocq `4.2.2` | 106 | `637` statements (`447` Theorems + `190` Lemmas), `0` custom axioms (`366/447` closed) | `60` theorems + `16` lemmas on `Values` (upstream CompCert `3.18`) + `54` `Offsetmap_core` bridge theorems | 9 (`int_val:549`, `narrow {0}/{-0.0}`, `assume_pointer`, `widen` + 5 float/int crashes) | `5,991` cases, `0` failures (`40` Frama-C unsound, `16` crashes) | `18,231` records, `54,618` checks, `0` failures |
| **`Octagons_core`** (Relational octagons over `Ival`/`Fval`) | [`./octagons-verified/`](./octagons-verified/README.md) | Rocq `9.2.0` + Flocq `4.2.2` | 57 | `386` statements (`205` Theorems + `181` Lemmas), `0` custom axioms (`57/205` closed, `148` `Stdlib.Reals`-only) | `50` theorems + `10` lemmas on `Integers`/`Floats`/`Values` (upstream CompCert `3.18`) | 3 (`self_indirect_sub_delta`, `minuspp_unscaled`, `eval_ne_missing`) | `7,443` cases, `0` failures (`2` Frama-C unsound) | `25,254` records, `34,126` checks, `0` failures |
| **`Model_core`** (`Memory_zone`, `Locations`, `Lmap_bitwise`, `Lmap` / `Cvalue.Model`) | [`./model-verified/`](./model-verified/README.md) | Rocq `9.2.0` + CompCert `3.18` (composed on all four value-level theories) | 116 | `695` statements (`327` Theorems + `368` Lemmas), `0` custom axioms (`320/327` closed, `7` `Stdlib.Reals`-only `Mem.load` corollaries) | `28` theorems + `26` lemmas on multi-block `Mem.mem` (`Memory`/`Memdata`/`Values`, upstream CompCert `3.18`) | 11 (6 soundness, 1 crash, 4 precision) | `20,632` cases, `0` failures (`60` Frama-C unsound, `4` crashes) | `55,230` records, `220,920` checks, `0` failures |
| **`Engine_core`** (`Alarmset`, expression evaluation, statement transfer, loop fixpoint; capstone) | [`./engine-verified/`](./engine-verified/README.md) | Rocq `9.2.0` + Flocq `4.2.2` + CompCert `3.18` `Clight` / `ClightBigstep` (composed on the five value and memory theories) | 64 | `159` Theorems + `443` Lemmas in seven core files plus negative witnesses, `0` own axioms (of the `159`: `99` closed, `46` `Stdlib.Reals`-only, `14` with CompCert's two `Events` parameters) | `32` theorems + `15` lemmas on `Clight.eval_expr` / `eval_lvalue` and `ClightBigstep.exec_stmt` (upstream CompCert `3.18`) | 2 catalogued with negative witnesses (1 kernel soundness, modelled only; 1 `Alarmset` precision, fixed by `as_combine`) | `19,511` `Alarmset` cases + `608` snippets (`97,414` checks), `0` failures (`0` Frama-C unsound in the sweep) | `92` programs, `17,251` records, `53,347` checks, `0` failures |
| **`Gauges_core`** (Eva gauges domain: bounds, gauges, loop stack, transfer) | [`./gauges-verified/`](./gauges-verified/README.md) | Rocq `9.2.0` + CompCert `3.18` `Clight` / `ClightBigstep` (composed on `IvalVerified` and `CvalueVerified`) | 92 | `572` statements (`332` Theorems + `240` Lemmas), `0` own axioms (`305` closed, `10` `Stdlib.Reals`-only, `17` with CompCert's two `Events` parameters) | `73` theorems + `40` lemmas on `Integers` / `Values` (value level, `46` theorems), `Clight.eval_expr` and `ClightBigstep.exec_stmt` (upstream CompCert `3.18`) | 2 catalogued with negative witnesses (1 soundness, 1 `soundness_outside_iso_c`), fixed in the model | `150` snippets and the oracle programs under the live gauges domain (`25,908` + `149,512` checks) and under the extracted domain (`77,581` checks), `0` failures (`2` Frama-C defects reproduced) | `143` programs, `20,433` records, four-way agreement |

Detailed technical reports for each domain:
- `Ival_core` dual-track metrics, precision breakdown, and TCB audit: [`./ival-verified/COMPARISON.md`](./ival-verified/COMPARISON.md)
- `Fval_core` axiom audit, symbol-by-symbol shim audit, precision breakdown, and C99 oracle audit: [`./fval-verified/TCB_AUDIT.md`](./fval-verified/TCB_AUDIT.md)
- `Offsetmap_core` zero-axiom audit, symbol-by-symbol `zarith_shim.ml` audit, 66-op precision breakdown, and C99 byte-memory oracle audit: [`./offsetmap-verified/TCB_AUDIT.md`](./offsetmap-verified/TCB_AUDIT.md)
- `Cvalue_core` axiom audit, shared shim audit, 106-op precision breakdown, and C99 oracle audit: [`./cvalue-verified/TCB_AUDIT.md`](./cvalue-verified/TCB_AUDIT.md)
- `Octagons_core` axiom audit, byte-identical shim audit, 57-op precision breakdown, and C99 relational oracle audit: [`./octagons-verified/TCB_AUDIT.md`](./octagons-verified/TCB_AUDIT.md)
- `Model_core` axiom audit (including the 7 `Stdlib.Reals`-only `Mem.load` corollaries), Zarith-only shim audit, extraction hygiene, and C99 multi-object oracle audit: [`./model-verified/TCB_AUDIT.md`](./model-verified/TCB_AUDIT.md); defect catalog and 116-op precision comparison: [`./model-verified/README.md`](./model-verified/README.md)
- `Engine_core` three-class axiom audit (closed, `Stdlib.Reals`-only, CompCert's two `Events` parameters), shim parity and the hand-written `B754_finite` extraction realization, oracle and probe audit: [`./engine-verified/TCB_AUDIT.md`](./engine-verified/TCB_AUDIT.md); what the theorems claim and do not claim, sound fallbacks, defect catalog and precision comparison: [`./engine-verified/README.md`](./engine-verified/README.md)
- `Gauges_core` three-class axiom audit, Zarith-only shim parity, extraction realizations, the unverified glue that registers the extracted code as an Eva domain, oracle and probe audit: [`./gauges-verified/TCB_AUDIT.md`](./gauges-verified/TCB_AUDIT.md); design decisions, what the theorems claim and do not claim, findings and precision comparison: [`./gauges-verified/README.md`](./gauges-verified/README.md)

---

## Tools and Technologies Used

All proof and extraction toolchains are pinned inside reproducible Dockerfiles and executed offline (`--network=none`) during verification:

| Category | Tools & Pinned Versions | Role in the Initiative |
| :--- | :--- | :--- |
| **Interactive Theorem Prover** | Rocq `9.2.0`, `rocq-stdlib 9.2.0` | Primary proof assistant, `Print Assumptions` axiom auditor, and OCaml code extractor across all eight stages (pinned for direct `coq-compcert.3.18` compatibility). |
| **Floating-Point Formalization** | Flocq `4.2.2` (`coq-flocq.4.2.2`) | Formal IEEE-754 `binary32`/`binary64` semantics (`BinarySingleNaN` and payload-bearing `IEEE754.Binary`) for `Fval_core`, `Cvalue_core`, and `Octagons_core`. |
| **Deductive OCaml Verification** | Cameleer (pinned `d9899b8e`, headless patches), GOSPEL (pinned `c20125ae`), Why3 `1.8.2` | In-place GOSPEL contract verification on OCaml source (`Ival_core` Track A). |
| **SMT Solvers (Track A)** | Alt-Ergo `2.6.4`, CVC5 `1.1.2`, Z3 `4.13.3` | Automated VC discharge and negative-witness rejection for `Ival_core` Track A. |
| **C99 Semantics Reference** | Upstream CompCert `3.18` (`coq-compcert.3.18`) | Direct Rocq imports of `compcert.lib.{Integers,Floats,IEEE754_extra}` and `compcert.common.{Memdata,Memory,Values}` (zero manual mirrors), including the multi-block `Mem.mem` bridge of `Model_core` and, for `Engine_core` and `Gauges_core`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`. |
| **OCaml & Arbitrary Precision** | OCaml `5.5.2` (and `4.14.5` for Track A), `dune`, `ocamlfind`, Zarith `1.14` (GMP) | Native compilation of verified/extracted domains and unbounded integer arithmetic. |
| **C99 Compilers & Math Runtime** | GCC `14.2.0`, Clang `19.1.7`, glibc `libm` / `<fenv.h>` | Compiling `float_shim_stubs.c` (`-frounding-math`) and generating independent four-way C99 ground-truth oracles. |
| **Reference Static Analyzer** | Frama-C `34.0~beta` (Selenium) inside `framac-analysis:latest` | Live `Frama_c_kernel` baseline for differential testing and bug reproduction. |
| **Containers & Host QA** | Docker (`--network=none` replay), Python `>=3.14`, `pytest` (`pytest-xdist`), `ruff`, `mypy` | Reproducible offline verification runs, JSON report validation, source hygiene checks, and integration tests. |

---

## Assumptions and Trusted Computing Base (TCB)

Formal verification narrows what you have to trust, rather than eliminating trust altogether. The assumptions and TCB for this initiative are explicitly audited and bounded as follows:

1. **Logical Axiom Footprint**
   - **`Ival_core` Track B (Rocq):** Zero axioms (`127/127` top-level theorems—including all `59` upstream CompCert `3.18` bridge theorems—print `Closed under the global context`; zero `Admitted`, `Axiom`, `Parameter`, or `Conjecture`).
   - **`Ival_core` Track A (Cameleer):** Zero `assume`/`axiom` in `ival_core.ml`, plus `18` mathematical axioms in [`./ival-verified/cameleer/z_spec.mli`](./ival-verified/cameleer/z_spec.mli) (`8` `gcd_z`, `2` Peano `pow2_z`, `8` two's-complement bitwise bounds), empirically tested against Zarith `1.14`.
   - **`Fval_core` (Rocq + Flocq):** Zero custom axioms (`92/162` top-level discrete theorems print `Closed under the global context`; the remaining `70/162` real-valued Flocq/CompCert theorems depend exclusively on the 4 standard `Stdlib.Reals` axioms required by Flocq's real-valued rounding model: `sig_forall_dec`, `sig_not_dec`, `classic`, and `functional_extensionality_dep`).
   - **`Offsetmap_core` (Rocq 9.2.0 + CompCert 3.18):** Zero custom axioms (**`174/181` top-level theorems print `Closed under the global context`** — including 100% of all `155` core and negative-witness theorems plus `19` discrete CompCert `Mem.alloc`/`Mem.store`/`Mem.loadbytes`/`Mem.storebytes`/`Undef`/`Fragment` bridge theorems; the `7` real `Mem.load` corollaries depend exclusively on the 4 standard `Stdlib.Reals` axioms pulled in by upstream CompCert `Memdata.decode_val`'s `Mfloat32`/`Mfloat64` branches).
   - **`Cvalue_core` (Rocq 9.2.0 + Flocq 4.2.2 + CompCert 3.18):** Zero custom axioms (`447/447` top-level theorems audited: **`366` print `Closed under the global context`** — including all `18` `NegativeWitnesses.v` refutations and all `54` discrete `Offsetmap_core` composition bridge theorems — and the remaining `81` Flocq/CompCert real-arithmetic theorems depend exclusively on the same 4 standard `Stdlib.Reals` axioms; `unexpected_axioms: []`).
   - **`Octagons_core` (Rocq 9.2.0 + Flocq 4.2.2 + CompCert 3.18):** Zero custom axioms (`205/205` top-level theorems audited: **`57` print `Closed under the global context`** — including all `8` `NegativeWitnesses.v` refutation and fixed-spec theorems — and the remaining `148` theorems over `OVFloat` / `Float` / `Float32` branches depend exclusively on the same 4 standard `Stdlib.Reals` axioms; `unexpected_axioms: []`).
   - **`Model_core` (Rocq 9.2.0 + CompCert 3.18):** Zero custom axioms (`327/327` top-level theorems audited: **`320` print `Closed under the global context`**, including all `31` `NegativeWitnesses.v` theorems and `21` of the `28` multi-block CompCert bridge theorems; the remaining `7` are the integer-chunk `Mem.load` corollaries `compcert_load_{int32,int64,int8unsigned,int8signed,int16unsigned,int16signed,bool}_m_find_sound`, allow-listed by name, which depend exclusively on the same 4 standard `Stdlib.Reals` axioms pulled in by `Memdata.decode_val`'s float branches; `unexpected_axioms: []`).
   - **`Engine_core` (Rocq 9.2.0 + Flocq 4.2.2 + CompCert 3.18 `Clight`):** Zero axioms of its own, in three audited classes. Of the `159` theorems of its seven core proof files, **`99` print `Closed under the global context`** (all `61` `AlarmsetSpec.v` theorems, the fixpoint-solver and state-lattice results), `46` theorems over `Clight.eval_expr`, CompCert floats or `Mem.load` depend exclusively on the same 4 standard `Stdlib.Reals` axioms, and the `14` theorems stated over `ClightBigstep.exec_stmt` depend on those 4 axioms plus the two parameters that upstream CompCert `3.18` itself declares, `Events.external_functions_sem` and `Events.inline_assembly_sem` (the uninterpreted semantics of external calls and inline assembly; the engine analyzes calls and builtins to top and uses no property of them).
   - **`Gauges_core` (Rocq 9.2.0 + CompCert 3.18 `Clight`):** Zero axioms of its own, in the same three audited classes. Of its `332` theorems, **`305` print `Closed under the global context`** (every theorem of the bounds, lattice, transfer, API and negative-witness files, and `46` of the `73` bridge theorems), `10` bridge theorems over Clight expression evaluation depend exclusively on the 4 standard `Stdlib.Reals` axioms, and `17` bridge theorems about Clight statements and loops depend on those 4 axioms plus `Events.external_functions_sem` and `Events.inline_assembly_sem`; `unexpected_axioms: []`.
2. **Proof Assistant, Extraction, and Runtime Toolchain**
   - We trust the Rocq `9.2.0` kernel and OCaml extractor, Flocq `4.2.2`'s IEEE-754 definitions, upstream `coq-compcert.3.18`'s `compcert.lib` and `compcert.common` C99 semantics definitions, OCaml `5.5.2` (`ocamlopt`), Zarith `1.14` / GMP, GCC `14.2.0` + glibc `libm`, and hardware IEEE-754 compliance (and on Track A, the patched Cameleer translator, Why3 `1.8.2`, and SMT solvers Alt-Ergo/CVC5).
3. **Audited Extraction Shims**
   - **`Ival_core` Track B:** [`./ival-verified/rocq/zarith_shim.ml`](./ival-verified/rocq/zarith_shim.ml) (`121` LoC, `29` referenced symbols). `z_pow` uses `Z.to_int` on `cast` bit-widths (bounded in practice), and `shift_left` enforces a `1024`-bit OOM-safe cap in Rocq.
   - **`Fval_core`:** `607` LoC across [`./fval-verified/rocq/zarith_shim.ml`](./fval-verified/rocq/zarith_shim.ml) (`121` LoC), [`./fval-verified/rocq/float_shim.ml`](./fval-verified/rocq/float_shim.ml) (`361` LoC), and [`./fval-verified/rocq/float_shim_stubs.c`](./fval-verified/rocq/float_shim_stubs.c) (`125` LoC). The C stubs execute native `float` (`binary32`) and `double` (`binary64`) operations using `fesetround()` with `volatile` barriers and `-frounding-math`, always restoring the caller's rounding mode (`FE_TONEAREST`) before returning to OCaml, while integer-to-float conversions (`f_of_Z`) run in pure double-rounding-free Zarith.
   - **`Offsetmap_core`:** [`./offsetmap-verified/rocq/zarith_shim.ml`](./offsetmap-verified/rocq/zarith_shim.ml) (`121` LoC, `23` referenced symbols, zero C stubs, zero float shim, zero unsafe primitives).
   - **`Cvalue_core`:** The same `607`-LoC shim layer as `Fval_core` ([`./cvalue-verified/rocq/zarith_shim.ml`](./cvalue-verified/rocq/zarith_shim.ml), [`./cvalue-verified/rocq/float_shim.ml`](./cvalue-verified/rocq/float_shim.ml), [`./cvalue-verified/rocq/float_shim_stubs.c`](./cvalue-verified/rocq/float_shim_stubs.c)), mechanically asserted byte-identical to [`./fval-verified/rocq/`](./fval-verified/README.md) by the domain test suite; the extracted code references `37` `Zarith_shim.*` symbols and `22` `Float_shim.*` symbols (`3` rounding modes + `19` functions).
   - **`Octagons_core`:** The same byte-identical `607`-LoC shim layer reused from [`./fval-verified/rocq/`](./fval-verified/README.md) ([`./octagons-verified/rocq/zarith_shim.ml`](./octagons-verified/rocq/zarith_shim.ml), [`./octagons-verified/rocq/float_shim.ml`](./octagons-verified/rocq/float_shim.ml), [`./octagons-verified/rocq/float_shim_stubs.c`](./octagons-verified/rocq/float_shim_stubs.c)); the extracted code references only `24` `Zarith_shim.*` symbols and `11` `Float_shim.*` symbols (directed-rounding `f_add` under `DN`/`UP`, classification, ordering, and negation).
   - **`Model_core`:** Only [`./model-verified/rocq/zarith_shim.ml`](./model-verified/rocq/zarith_shim.ml) (`121` LoC), mechanically asserted byte-identical to [`./fval-verified/rocq/zarith_shim.ml`](./fval-verified/rocq/zarith_shim.ml); the extracted code references `23` `Zarith_shim.*` symbols and no float shim or C stub, because stored values are the scalar, pointer-free `V_Or_Uninitialized` offsetmaps of `Offsetmap_core` (a smaller TCB than `Cvalue_core`'s `607`-LoC shim layer, at the price of not modelling full `Cvalue.V` memory contents).
   - **`Engine_core`:** The same byte-identical `607`-LoC shim layer as `Fval_core` ([`./engine-verified/rocq/zarith_shim.ml`](./engine-verified/rocq/zarith_shim.ml), [`./engine-verified/rocq/float_shim.ml`](./engine-verified/rocq/float_shim.ml), [`./engine-verified/rocq/float_shim_stubs.c`](./engine-verified/rocq/float_shim_stubs.c)); the extracted code references `41` `Zarith_shim.*` names and `19` `Float_shim.*` names. In addition, [`./engine-verified/rocq/Extract.v`](./engine-verified/rocq/Extract.v) carries a hand-written realization of the Flocq constructor `B754_finite` (`Stdlib.ldexp` on the mantissa and exponent, used once, in `B2BSN`, to convert CompCert floating-point constants) and exact realizations of `Z.to_pos`, `Z.even`, `Pos.div2`, `Pos.iter` and `Pos.size`. The translation of C text to the mini-AST and the C99 oracle in [`./engine-verified/diff/`](./engine-verified/README.md) are unverified and used for testing only.
   - **`Gauges_core`:** Only [`./gauges-verified/rocq/zarith_shim.ml`](./gauges-verified/rocq/zarith_shim.ml) (`121` LoC), mechanically asserted byte-identical to [`./fval-verified/rocq/zarith_shim.ml`](./fval-verified/rocq/zarith_shim.ml); the extracted code references `24` `Zarith_shim.*` names (the type `z` and `23` values) and no float shim or C stub. The glue in [`./gauges-verified/diff/diff_probe.ml`](./gauges-verified/diff/diff_probe.ml) that registers the extracted code as an Eva domain, and the C99 oracle, are unverified and used for testing only.
4. **ISO C99 Semantic Assumptions**
   - Concrete machine integers are standard two's-complement 8/16/32/64-bit types; concrete C floating-point execution uses IEEE-754 `binary32`/`binary64` in default round-to-nearest-even (`FE_TONEAREST`); and soundness holds under explicit ISO C99 undefined-behavior guards (nonzero divisor, no `INT_MIN / -1`, valid shift count `0 <= y < width`, non-overflowing signed left shift, and finite in-range float-to-integer casts).

---

## Limitations of the Initiative So Far

This repository is an active, staged verification effort. Important boundaries and unaddressed areas as of today:

1. **Isolated Prototypes — Not Yet Integrated into Frama-C**
   - Zero modifications have been made to Frama-C's codebase. The verified OCaml modules are tested in isolation and via a differential plugin harness, not yet wired into `Frama_c_kernel` or benchmarked on whole-program Eva analyses. Production concerns such as hash-consing, memoization caches, physical-equality (`==`) fast paths, and allocation/throughput profiles against Frama-C's native domains have not yet been evaluated.
2. **Higher-Level Eva Layers Remain Outside Current Scope**
   - The six domains cover Eva's core numerical values (`Ival_core`, `Fval_core`), bit-level memory slices (`Offsetmap_core`), unified integer/float/pointer values with forward/backward transfer functions (`Cvalue_core`), the relational octagon domain (`Octagons_core`), and the whole-program memory state built on top of offsetmaps (`Model_core`: `Memory_zone` / `Locations.Zone`, `Locations` + `Addresses.Bits`, `Lmap_bitwise`, `Lmap`, and `Cvalue.Model`). Major higher-level components remain outside the current verified scope and are candidates for future stages:
     - Other relational and symbolic Eva domains, such as `Equality`. The `Gauges` domain is covered by `Gauges_core` as a standalone model (see its scope boundaries below), not as a replacement wired into Eva.
     - The parts of Eva's engine that `Engine_core` does not cover: function calls and builtins, `switch` and `goto`, interprocedural analysis, state partitioning (`slevel`), the iteration strategy and widening placement of the real dataflow engine, and convergence of widening. `Engine_core` verifies alarm sets, expression evaluation, intraprocedural statement transfer and a fuel-bounded loop solver against Clight, not against Frama-C's C front-end (CIL) semantics.
3. **Domain-Specific Scope Boundaries**
   - **`Ival_core`:** Models congruence intervals (`Int_interval`) without Frama-C's `Int_set` small-set representation. On bounded constant-bit-mask and small-set bitwise cases, Frama-C's bit-by-bit `BitwiseOperator` + `Int_set` enumeration can still be tighter than `Ival_core` (whereas `Ival_core` Track B is tighter on half-unbounded operands and `shift_right`).
   - **`Fval_core`:** Covers IEEE-754 `binary32` (`Single`) and `binary64` (`Double`) only. It does **not** cover x87 80-bit `long double`, `binary128` (`__float128`), dynamic rounding modes inside analyzed C code (`fesetround` calls in target C programs), transcendental `libm` functions (`sin`, `cos`, `exp`, `log`, `pow`), fused multiply-add (`fma`), or `NaN` sign/payload preservation (matching Frama-C `Fval`'s canonical single-NaN flag; the CompCert bridge is universally quantified over NaN payload propagation).
   - **`Offsetmap_core`:** Models `V_Or_Uninitialized` over scalar congruence intervals (`VBot | VZero | VInt | VTop`) with explicit `{ v_init; v_esc }` flags (without pointer/garbled-mix bases or small-set `Int_set` enumeration); `c99_load_int64_sound` carries the explicit `no_fragments` precondition ruling out CompCert `Many64` opaque spill fragments on 64-bit targets.
   - **`Cvalue_core`:** Small sets are bounded by the extraction API's `small_cardinal` default (`sc_default = 8`) before promotion to a congruence interval, so Frama-C's own `Ival.Set` and bit-by-bit `BitwiseOperator` remain tighter on some small-set arithmetic and bitwise cases (`514` Frama-C-tighter differential cases, mostly `api_iv_widen` thresholds, `api_iv_join`, and `api_iv_bitwise_*`). Integer `{0}` and IEEE-754 `+0.0` / `-0.0` are kept as canonically distinct representations, which accounts for most of the `29` incomparable cases. The `Offsetmap_core` composition is proved through the `cval_or_uninit` embedding, not through a verified `Cvalue.Model`.
   - **`Octagons_core`:** Float diamonds are tracked over `binary64` intervals (`binary32` enters only through the `Float32.to_double` bridge lifting), and the real-sound `fval_add_real` / `fval_sub_real` fall back to top whenever an endpoint is infinite or `NaN` may be present, where Frama-C tracks infinite bounds and `NaN` flags separately (most of the `484` Frama-C-tighter differential cases). Integer joins use the congruence-interval hull rather than Frama-C's small `Ival.Set`. Memory-zone dependencies are modeled abstractly for invalidation (`oct_kill_zone`, `oct_kill_zones`); pointer subtraction scaling and self-indirect assignments are validated through the differential C-program reproductions, not a verified C front-end.
   - **`Model_core`:** Memory contents are the scalar `V_Or_Uninitialized` offsetmaps of `Offsetmap_core`, so `Cvalue.Model` is verified over pointer-free contents (no addresses or garbled mixes stored in memory, no full `Cvalue.V`). `Bits.convert_absolute_addresses` / `remove_absolute_addresses`, alignment, and `Base.final_empty_struct` are not modelled. Unbound variable bases are joined with their real default (uninitialized) rather than Bottom, stored values are congruence intervals without small sets, and narrowing never cuts allocated bases to Bottom; `api_m_join`, `api_m_widen` and `api_m_narrow` account for `403` of the `666` Frama-C-tighter differential cases; soundness is checked by the probe on sampled point sets over a fixed window of bases and offsets.
   - **`Engine_core`:** Statement theorems are containment results for terminating `ClightBigstep` executions without undefined behaviour; "no alarm implies defined" is proved as expression-level and assignment-level progress, with alignment and block liveness as premises. Calls, builtins, `switch`, `goto` and an exhausted fixpoint fuel go to top; assignments are precise only for integer values on a non-top memory; floating-point loads, pointer-typed loads with pointer fragments, pointer-minus-pointer subtraction, pointer comparisons and the float-to-integer alarm are not precise; the composite environment of the mini-AST API is empty. Frama-C's default configuration is tighter on `87` of the `268` observed variables of the oracle programs and on `1,566` of the `3,598` of the generated snippets. Kernel evaluation (`vm_compute`) of configurations that run interval narrowing is stuck inside Rocq on an opaque accessibility proof of `IvalVerified`; extraction is unaffected.
   - **`Gauges_core`:** Maps are association lists and upstream's `assert false` and exception paths are made total with options. Soundness of the pointer cases rests on three stated assumptions of the model (offsets into a variable never overflow; absolute-address arithmetic wraps at pointer width without alarm; a pointer cast to a narrower integer is an unknown integer). The CompCert bridge covers integer temporaries only: pointer arithmetic, memory-resident variables, calls, `switch`, `goto` and floats are not bridged, there is no nested-loop instance, and nothing is claimed for `Out_return` or for non-terminating executions. In the live comparison the extracted domain is less precise than upstream's gauges domain on `99` of the `2,072` compared show points of the generated snippets and on `3` of the `634` of the oracle programs.
4. **Platform and Concurrency Scope of the C99 Floating-Point Shim**
   - [`./fval-verified/rocq/float_shim_stubs.c`](./fval-verified/rocq/float_shim_stubs.c) relies on GCC `-frounding-math` and C99 `<fenv.h>` (`fesetround`) tested on Linux x86-64. Behavior on non-x86-64 architectures, other C compilers, or concurrent OCaml 5 multicore domains sharing/switching FPU control state has not yet been audited.
5. **Soundness vs. Optimality and Termination**
   - Every exported operation is proved well-formed and sound (with completeness/exactness proved for core lattice and predicate operations), but best-possible precision (optimality) is not proved for every arithmetic/bitwise transfer function, and widening convergence is not proved inside a full fixpoint solver.
6. **External Reference Image for Live Differential Tests**
   - All offline Rocq and Cameleer verification images build directly from the Dockerfiles in this repository, whereas the live Frama-C differential + C99 oracle suite requires an external Frama-C `34.0~beta` container image (`FRAMAC_IMAGE`, defaulting to `framac-analysis:latest`) that is not built from a Dockerfile checked into this repo.
7. **Compiler Versions in C99 Oracles**
   - The C99 ground-truth oracles currently use Debian 13 (Trixie)'s default stable compilers (`GCC 14.2.0` and `Clang 19.1.7`) inherited from the reference container rather than the latest upstream GCC/Clang releases.

---

## Repository Layout

- [`./ival-verified/`](./ival-verified/README.md) — Dual-track formal verification of `Int_interval` / `Ival` (Track A Cameleer + GOSPEL + Why3 and Track B Rocq `9.2.0` + Zarith extraction), upstream CompCert `3.18` integer bridge, negative witnesses, live diff + C99 oracle, and head-to-head comparison ([`./ival-verified/COMPARISON.md`](./ival-verified/COMPARISON.md)).
- [`./fval-verified/`](./fval-verified/README.md) — Formal verification of `Float_interval` / `Fval` (`Single` binary32 and `Double` binary64) in Rocq `9.2.0` + Flocq `4.2.2`, upstream CompCert `3.18` `Floats` bridge, negative witnesses, audited Zarith/IEEE-754 shims, live diff + C99 oracle, and full TCB audit ([`./fval-verified/TCB_AUDIT.md`](./fval-verified/TCB_AUDIT.md)).
- [`./offsetmap-verified/`](./offsetmap-verified/README.md) — Formal verification of `Int_Intervals`, `Tr_offset`, `V_Or_Uninitialized`, and periodic bit-level `Offsetmap` / `Cvalue.V_Offsetmap` in Rocq `9.2.0` (`174/181` theorems `Closed under the global context`, `0` custom axioms), upstream CompCert `3.18` `Memdata`/`Memory` bridge, 4 negative witnesses, audited Zarith shim, live diff + C99 byte-memory oracle, and full TCB audit ([`./offsetmap-verified/TCB_AUDIT.md`](./offsetmap-verified/TCB_AUDIT.md)).
- [`./cvalue-verified/`](./cvalue-verified/README.md) — Formal verification of `Int_set`, unified `Ival`, `Addresses.Bytes`, `Cvalue.V`, `Cvalue_forward`, and `Cvalue_backward` (106 exported operations) in Rocq `9.2.0` + Flocq `4.2.2`, direct upstream CompCert `3.18` `Values` bridge (`60` theorems), end-to-end `Offsetmap_core` composition bridge (`54` theorems), 9 formal bug refutations, byte-identical `fval-verified` shims, live diff + 18,231-record C99 oracle, and full TCB audit ([`./cvalue-verified/TCB_AUDIT.md`](./cvalue-verified/TCB_AUDIT.md)).
- [`./octagons-verified/`](./octagons-verified/README.md) — Formal verification of the relational `Octagons` domain (57 exported operations over `IvalVerified` and `FvalVerified`) in Rocq `9.2.0` + Flocq `4.2.2` (`386` statements, `205/205` theorems audited, `0` custom axioms), direct upstream CompCert `3.18` `Integers`/`Floats`/`Values` bridge (`50` theorems), 3 formal bug refutations against `octagons.ml`, byte-identical `fval-verified` shims, live diff + 25,254-record C99 relational oracle, and full TCB audit ([`./octagons-verified/TCB_AUDIT.md`](./octagons-verified/TCB_AUDIT.md)).
- [`./model-verified/`](./model-verified/README.md) - Formal verification of the whole-program memory layer (`Memory_zone`, `Locations` + `Addresses.Bits`, `Lmap_bitwise`, `Lmap` and `Cvalue.Model`; 116 exported operations) in Rocq `9.2.0` composed on `IvalVerified`, `FvalVerified`, `OffsetmapVerified` and `CvalueVerified` (`695` statements, `327/327` theorems audited, `0` custom axioms), upstream CompCert `3.18` multi-block `Mem.mem` bridge (`28` theorems), 11 formal bug refutations, byte-identical Zarith shim, live diff + 55,230-record C99 multi-object oracle, and full TCB audit ([`./model-verified/TCB_AUDIT.md`](./model-verified/TCB_AUDIT.md)).
- [`./engine-verified/`](./engine-verified/README.md) - Capstone formal verification of the Eva interpreter core (`Alarmset`, expression and lvalue evaluation, statement transfer, loop fixpoint solver; 64 exported operations) in Rocq `9.2.0` composed on `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified` and `ModelVerified`, proved against upstream CompCert `3.18` `Clight` / `ClightBigstep` (`32` bridge theorems, `0` own axioms, three audited axiom classes), byte-identical `fval-verified` shims, live diff in three parts (`Alarmset` API, 92-program C99 oracle, 608 generated snippets), and full TCB audit ([`./engine-verified/TCB_AUDIT.md`](./engine-verified/TCB_AUDIT.md)).
- [`./gauges-verified/`](./gauges-verified/README.md) - Formal verification of the Eva gauges domain (92 exported operations) in Rocq `9.2.0` composed on `IvalVerified` and `CvalueVerified` (`572` statements, `332/332` theorems audited, `0` own axioms, three audited axiom classes), upstream CompCert `3.18` `Clight` / `ClightBigstep` bridge (`73` theorems), 10 negative-witness entries (2 live defects, 5 design-level findings, 3 preconditions), byte-identical Zarith shim, live diff in five parts (143-program C99 oracle, 150 generated snippets, direct calls, and the extracted code run as an Eva domain), and full TCB audit ([`./gauges-verified/TCB_AUDIT.md`](./gauges-verified/TCB_AUDIT.md)).
- [`./docs/PLAN_GAUGES_VERIFIED.md`](./docs/PLAN_GAUGES_VERIFIED.md) - Completed architecture, swarm topology, deviations and results for `Gauges_core`.
- [`./docs/PLAN_ENGINE_VERIFIED.md`](./docs/PLAN_ENGINE_VERIFIED.md) - Completed architecture, swarm topology, deviations and results for `Engine_core`.
- [`./docs/PLAN_MODEL_VERIFIED.md`](./docs/PLAN_MODEL_VERIFIED.md) - Completed architecture, swarm topology and shipped outcome summary for `Model_core`.
- [`./docs/PLAN_OCTAGONS_VERIFIED.md`](./docs/PLAN_OCTAGONS_VERIFIED.md) — Completed architecture and verification plan, with shipped outcome summary, for `Octagons_core`.
- [`./docs/PLAN_CVALUE_VERIFIED.md`](./docs/PLAN_CVALUE_VERIFIED.md) — Completed swarm execution and formal verification blueprint for `Cvalue_core`.
- [`./docs/PLAN_OFFSETMAP_VERIFIED.md`](./docs/PLAN_OFFSETMAP_VERIFIED.md) — Completed verification blueprint and shipped-vs-planned summary for `Offsetmap_core`.
- [`./AGENTS.md`](./AGENTS.md) — Workspace rules: upstream bug-report routing, offline Docker execution under Docker VMM on OneDrive, and the unified Track B stack and hygiene requirements.
- [`./pyproject.toml`](./pyproject.toml) — Pytest, Ruff, and mypy configuration for the host and Docker test suites.

---

## Quick Start (Windows PowerShell)

### Prerequisites

- **Host checks:** Python `>=3.14` with dev dependencies (`pytest`, `pytest-xdist`, `ruff`, `mypy`).
- **Offline proof replay:** Docker Desktop (or Docker Engine) to build and run the pinned verification images with `--network=none`.
- **Live Frama-C differential tests (optional):** A local Frama-C `34.0~beta` container image (`framac-analysis:latest`, or override via `$env:FRAMAC_IMAGE="..."`).

### 1. Host Unit Tests & Linters

Validates checked-in proof/diff reports, Rocq/OCaml source hygiene (no `Admitted`, custom axioms, `Obj.magic`, `assert false`, `==`, or mutable refs), LF line endings, and Markdown relative links:

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest -n auto
python -m ruff check ival-verified/tests fval-verified/tests offsetmap-verified/tests cvalue-verified/tests octagons-verified/tests model-verified/tests engine-verified/tests gauges-verified/tests
python -m ruff format --check ival-verified/tests fval-verified/tests offsetmap-verified/tests cvalue-verified/tests octagons-verified/tests model-verified/tests engine-verified/tests gauges-verified/tests
python -m mypy ival-verified/tests fval-verified/tests offsetmap-verified/tests cvalue-verified/tests octagons-verified/tests model-verified/tests engine-verified/tests gauges-verified/tests
```

### 2. Build Verification Images (One-Time)

```powershell
docker build -f ival-verified/docker/Dockerfile.cameleer -t ival-cameleer:local ival-verified
docker build -f ival-verified/docker/Dockerfile.rocq -t ival-rocq:local ival-verified
docker build -f fval-verified/docker/Dockerfile.rocq -t fval-rocq:local fval-verified
docker build -f offsetmap-verified/docker/Dockerfile.rocq -t offsetmap-rocq:local offsetmap-verified
docker build -f cvalue-verified/docker/Dockerfile.rocq -t cvalue-rocq:local cvalue-verified
docker build -f octagons-verified/docker/Dockerfile.rocq -t octagons-rocq:local octagons-verified
docker build -f model-verified/docker/Dockerfile.rocq -t model-rocq:local model-verified
docker build -f engine-verified/docker/Dockerfile.rocq -t engine-rocq:local engine-verified
docker build -f gauges-verified/docker/Dockerfile.rocq -t gauges-rocq:local gauges-verified
```

### 3. Re-Run Offline Proofs Directly (Optional, No Frama-C Image Required)

Per [`./AGENTS.md`](./AGENTS.md) Section 2, `-v` host bind mounts can hang under Docker Desktop's Docker VMM on OneDrive paths, so every offline run uses `docker create --network=none` + `docker cp` + `docker start -a` + `docker rm -f`, and copies the inputs into a writable path (`/tmp/work`) inside the container. The commands below mirror the offline jobs in each domain's test suite; add a `docker cp "${cid}:/tmp/work/rocq/rocq_report.json" <domain>/rocq/rocq_report.json` before `docker rm` to refresh a checked-in report.

```powershell
# Ival_core Track B (Rocq 9.2 + CompCert 3.18 bridge + OCaml extraction, ~29s)
$cid = docker create --network=none --entrypoint bash ival-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && bash /tmp/work/rocq/verify.sh"
try {
  docker cp ival-verified "${cid}:/tmp/src"
  docker start -a $cid
} finally {
  docker rm -f $cid | Out-Null
}

# Fval_core (Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 bridge + OCaml extraction, ~51s)
$cid = docker create --network=none --entrypoint bash fval-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && bash /tmp/work/rocq/verify.sh"
try {
  docker cp fval-verified "${cid}:/tmp/src"
  docker start -a $cid
} finally {
  docker rm -f $cid | Out-Null
}

# Offsetmap_core (Rocq 9.2 + CompCert 3.18 Memdata/Memory bridge + OCaml extraction, ~32s)
$cid = docker create --network=none --entrypoint bash offsetmap-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && bash /tmp/work/rocq/verify.sh"
try {
  docker cp offsetmap-verified "${cid}:/tmp/src"
  docker start -a $cid
} finally {
  docker rm -f $cid | Out-Null
}

# Ival_core Track A (Cameleer + GOSPEL + Why3 SMT, ~10 min)
$cid = docker create --network=none --entrypoint bash ival-cameleer:local -lc `
  "cp -r /tmp/src /tmp/work && WHY3_WORKERS=6 bash /tmp/work/cameleer/verify.sh"
try {
  docker cp ival-verified "${cid}:/tmp/src"
  docker start -a $cid
} finally {
  docker rm -f $cid | Out-Null
}
```

`Cvalue_core` and `Octagons_core` build as multi-theory dune workspaces that also need their sibling `IvalVerified`, `FvalVerified` (and, for `Cvalue_core`, `OffsetmapVerified`) theories copied into the container. Use the exact `docker cp` recipe in [`./octagons-verified/README.md`](./octagons-verified/README.md) (Section 2 of its reproducible commands) and the offline Docker integration job in [`./cvalue-verified/tests/test_cvalue_verified.py`](./cvalue-verified/tests/test_cvalue_verified.py) (run through Section 4 below). `Model_core` needs all four sibling theories: stage `model-verified/` together with `ival-verified/rocq`, `fval-verified/rocq`, `offsetmap-verified/rocq` and `cvalue-verified/rocq`, copy the staging directory to `/tmp/src` in `model-rocq:local`, and run `cp -r /tmp/src /tmp/work && cd /tmp/work/model-verified/rocq && bash verify.sh` (exact recipe in Section 2 of the reproducible commands of [`./model-verified/README.md`](./model-verified/README.md), and the offline job in [`./model-verified/tests/test_model_verified.py`](./model-verified/tests/test_model_verified.py)). `Engine_core` needs all five sibling theories (the four above plus `model-verified/rocq`), staged next to `engine-verified/` and run in `engine-rocq:local` with `cp -r /tmp/src /tmp/work && cd /tmp/work/engine-verified/rocq && bash verify.sh` (exact recipe in Section 2 of the reproducible commands of [`./engine-verified/README.md`](./engine-verified/README.md), and the offline job in [`./engine-verified/tests/test_engine_verified.py`](./engine-verified/tests/test_engine_verified.py)). `Gauges_core` is staged like `Model_core`, with the same four sibling theories next to `gauges-verified/`, and run in `gauges-rocq:local` with `cp -r /tmp/src /tmp/work && cd /tmp/work/gauges-verified/rocq && bash verify.sh` (exact recipe in the reproducible commands of [`./gauges-verified/README.md`](./gauges-verified/README.md), and the offline job in [`./gauges-verified/tests/test_gauges_verified.py`](./gauges-verified/tests/test_gauges_verified.py)).

### 4. Full Offline Proof + Live Frama-C Differential Integration Suite

Runs all host checks plus offline Cameleer/Rocq proof replay and live Frama-C `34.0~beta` differential + `gcc`/`clang` C99 oracle validation inside `$env:FRAMAC_IMAGE` (default `framac-analysis:latest`):

```powershell
$env:PYTHONIOENCODING="utf-8"
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest -n 3
Remove-Item Env:FRAMAC_DOCKER_TESTS
```
