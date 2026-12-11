# Trusted Computing Base Audit: Drop-In Integration

This audit lists what must be trusted, beyond the Rocq proofs of the `*-verified` stages, for the results of [`./README.md`](./README.md) to hold. The extracted cores themselves are audited in their stages (for instance [`../inout-sign-verified/TCB_AUDIT.md`](../inout-sign-verified/TCB_AUDIT.md), [`../ival-verified/README.md`](../ival-verified/README.md), [`../fval-verified/TCB_AUDIT.md`](../fval-verified/TCB_AUDIT.md), [`../cvalue-verified/TCB_AUDIT.md`](../cvalue-verified/TCB_AUDIT.md), [`../offsetmap-verified/README.md`](../offsetmap-verified/README.md), [`../model-verified/README.md`](../model-verified/README.md), [`../octagons-verified/TCB_AUDIT.md`](../octagons-verified/TCB_AUDIT.md), [`../gauges-verified/TCB_AUDIT.md`](../gauges-verified/TCB_AUDIT.md)); this file covers only the unverified boundary that connects them to Frama-C. The per-adapter notes with line references are [`./eva_plugins/verified_taint/NOTES.md`](./eva_plugins/verified_taint/NOTES.md), [`./eva_plugins/verified_symbolic_locs/NOTES.md`](./eva_plugins/verified_symbolic_locs/NOTES.md), [`./eva_plugins/verified_equality/NOTES.md`](./eva_plugins/verified_equality/NOTES.md), [`./eva_plugins/verified_octagon/NOTES.md`](./eva_plugins/verified_octagon/NOTES.md), [`./eva_plugins/verified_gauges/NOTES.md`](./eva_plugins/verified_gauges/NOTES.md), [`./eva_plugins/verified_bitwise/NOTES.md`](./eva_plugins/verified_bitwise/NOTES.md), and [`./eva_plugins/verified_multidim/NOTES.md`](./eva_plugins/verified_multidim/NOTES.md). See also [`./non_eva_patch/TCB_AUDIT.md`](./non_eva_patch/TCB_AUDIT.md) and [`./unified_patch/TCB_AUDIT.md`](./unified_patch/TCB_AUDIT.md).

## 1. What is used read-only

- Extracted cores, compiled at build time from their stage directories and never copied into `dropin-integration/` (host test `test_extracted_cores_not_vendored`):
  - Track 1: `inout_sign_core_rocq`, `equality_core_rocq`, `taint_core_rocq`, `symbolic_locs_core_rocq`, `octagons_core_rocq`, `gauges_core_rocq`, `bitwise_offsm_rocq`, `multidim_glue_rocq`.
  - Track 2: `ival_core_rocq`, `fval_core_rocq`, `builtins_float_core_rocq`, `cvalue_core_rocq`, `offsetmap_core_rocq`, `model_core_rocq`.
  - Non-Eva (`./non_eva_patch/`): `rte_core_rocq`, `acsl_typing_core_rocq`, `cil_core_rocq`, `cil_transform_core_rocq`, `wp_qed_core_rocq`, `wp_vc_core_rocq`, `wp_region_why3_core_rocq`.
- Shims: one `zarith_shim.ml` serves all cores. All copies except `ival-verified` and `offsetmap-verified` (which differ only in their first comment line) are byte-identical (`test_domain_core_shims_identical`, `test_ival_and_offsetmap_shims_differ_only_by_header`). `float_shim.ml` and `float_shim_stubs.c` are byte-identical in `fval-verified`, `symbolic-locs-verified`, `builtins-float-verified`, `octagons-verified`, and `cvalue-verified` (`test_float_shims_identical`).
- Build flags: extracted code is compiled with warnings disabled (`-w -a`), as in the stages. The C stubs are compiled with `-O2 -frounding-math -fPIC`.

## 2. Shared glue ([`./eva_plugins/common/dropin_glue.ml`](./eva_plugins/common/dropin_glue.ml))

It converts identifiers only and makes no abstract decision.

- **Bases.** `zid b = Z.of_int (Base.id b)`. Base ids are unique within a Frama-C project. The reverse table (`base_table`) is used for printing only. The `verified-symbolic-locs` adapter does not use it: its core requires positive ids for non-NULL bases, which `Base.id` does not guarantee, so that adapter interns bases itself (NULL is 0).
- **Types.** `typ_id` interns C types modulo `Cil_datatype.Typ.equal`, which is the test the native `Simple_memory.covers_base` performs.
- **Locations.** `view_of_bits` flattens `Addresses.Bits.t`:
  - `Top (Top, _)` becomes "all addresses";
  - `Top (Set s, _)` becomes "every offset of the bases in `s`";
  - `Map` becomes `(base id, offsets)` pairs, with offsets `Some l` exactly when `Ival.project_small_set` gives the finite set `l`, and `None` otherwise.
  No location information is lost: every case of the type is mapped, and `None` offsets make the cores treat the location as imprecise.
- **Project-scoped interning state.** Identifier interning tables and counters (`Dropin_glue.Base_table`/`Typ_table`/`Typ_counter`, `Dropin_bridge.Bij_tbl`/`Bij_rev`/`Bij_counter`, and per-adapter interning tables) use Frama-C `State_builder` monotonic states on `Ast.self`, ensuring strict isolation across `-then-on`, `Project.copy`, `Project.clear`, and `Project.save`/`Project.load` (verified by [`./eva_plugins/run_multiproject_test.sh`](./eva_plugins/run_multiproject_test.sh) across all 8 domains). Pure value-structural `Weak.Make` + `Ephemeron.K1` Patricia-tree caches operate strictly on Zarith-only Rocq terms and are re-interned bottom-up via `rehash` on `Project.load`. The "no mutable references" rule of [`../AGENTS.md`](../AGENTS.md) applies to extracted code, which is untouched.

## 3. Per-adapter boundary

### verified-sign ([`./eva_plugins/verified_sign/verified_sign.ml`](./eva_plugins/verified_sign/verified_sign.ml))

- **Computed by `Inout_sign_core`:**
  - the value lattice: `s_is_included`, `s_join`, `s_narrow`;
  - the forward and backward transfer functions: `inject_int`, `neg_unop`, `bitwise_not`, `logical_not`, `forward_binop`, `rewrap_integer`, `forward_cast`, `backward_binop`, `assume_non_zero`;
  - the whole memory model, `sm_*`: find, add, remove, join, inclusion, meet, scope removal, recursive start and finalize, and Mem_exec `filter`/`overwrite`/`reuse`.
- **Conversions.**
  - Eva binary operators map one to one to the core's `binop`; other operators map to `BOther`, which the core answers with top.
  - `Eval_typ.integer_range` maps to `irange`, and `Eval_typ.scalar_typ` to `TSInt`/`TSOther`.
  - Per location, the variable environment is built from `Base.Var (vi, Known (_, max))` exactly as the native `covers_base` reads it: size, interned type, integral, volatile.
  - The recursion substitution is read from `Eval.recursion.substitution`, the varinfo form of `base_substitution`.
- **Datatype.** States are the core's balanced search trees (Stdlib `FMapAVL`). Their shape is not canonical, so `compare`, `equal`, `hash` and `pretty` work on `sm_bindings`, the bindings the core enumerates in increasing base id; they are consistent with each other. The adapter no longer sorts.
- **Same as native (no reduction modelled):** `assume_bounded`, `assume_not_nan`, `assume_pointer`, `assume_aligned` and `assume_comparable` return `Unknown` with the value unchanged; `backward_unop` and `backward_cast` return no reduction; `relate` returns empty.
- **Collision fallback.** A base-substitution collision makes the core return `None`, where native code uses `assert false`. The adapter warns once and drops the state to top.

### verified-equality, verified-taint, verified-symbolic-locs, verified-octagon, verified-gauges

Their full boundary tables are in their `NOTES.md` files (section (a)). The points that matter for trust:

- **verified-equality.**
  - Expressions are translated to the core's `sym_expr`. Float constants are keyed by their IEEE-754 bit pattern, which is the fix of #117. The native `Hcexprs` is not used.
  - **Unproved assumption:** two Eva expressions with the same key have the same concrete value. It holds by construction of the translation: constants are bit-exact, lvalue keys carry the read type, and addresses are bit-level arithmetic.
  - Recursive `start_call`, recursive `finalize_call` (renaming-aware substitution and withdrawal, which fixes [#181](https://github.com/Harvester57/Frama-C-verification/issues/181) and is backed by `api_eqd_start_recursive_call_sound` / `api_eqd_finalize_recursive_call_sound` and `refute_recursive_subst_finalize`), and `relate` (`api_eqd_relate`) are computed by `Equality_core`.
  - `coop_eval` returns `Alarmset.all` (neutral for `Domain_product`'s `Alarmset.inter`), preserving `cvalue`'s `!\dangling` and `\initialized` alarms after `free()` or block-scope exit (fixing [#198](https://github.com/Harvester57/Frama-C-verification/issues/198), proved by `EvaGlue_core` theorem `fixed_eq_coop_eval_preserves_alarms`).
- **verified-taint.**
  - Zones are converted with the core's `insert_itv`/`api_z_add`. Unrepresentable zones over-approximate (top when added or tested, bottom when removed).
  - Recursive `start_call` (simultaneous pre-rename argument/callee evaluation + bit-exact base renaming) and recursive `finalize_call` (copy-to-original renaming + non-address-taken `withdrawal` restore), which eliminate all four witnesses of #33, are computed by `Taint_core` (`api_mt_start_recursive_call`, `api_mt_finalize_recursive_call`) and backed by two-execution non-interference soundness theorems (`api_mt_start_recursive_call_sound`, `api_mt_finalize_recursive_call_sound`). Multi-state auto-taint for buffer-writing functions (#47) delegates directly to `api_mt_auto_taint_buf`.
  - `-eva-secure-flow` does not auto-enable the verified domain (native `taint` still does).
- **verified-symbolic-locs.**
  - Bases are interned positively.
  - Expressions are encoded only in the fragment where the core's evaluation agrees with C. Anything else is never recorded and answers top.
  - Each `Cvalue.V` conversion is accepted only if it round-trips to a `V.equal` value.
  - Zones are converted from bits to bytes. This is the only inexact conversion, and it over-approximates (bit-fields).
- **verified-octagon.**
  - Relational diamond/octagon state, transitive saturation, lattice (`is_included`, `join`, `widen`, `narrow`), invalidation, comparison evaluation (including `!=`), and assignment transfers are computed by `Octagons_core`.
  - The adapter interns variables bijectively into `C.var_id`, rewrites C expressions into `+/- (X +/- Y - c)` with overflow/downcast guards, tracks bit-level `vdeps` and `modified` zones, checks `data`/`indirect` intersection before `api_oct_assign_self_shift` (#9), scales `MinusPP` by `sizeof` and guards `PlusPI`/`MinusPI` right-linearization (#10), and reverts recursive copy bases in `finalize_call` (#32).
- **verified-gauges.**
  - Lattice (`is_included`, `join`, `widen`, `narrow`), loop lifecycle (`enter_loop`, `inc`, `leave_loop`), expression translation with overflow/cast guards (`fits_in_type`), assignment transfer, backward loop-counter reduction (`api_assume`), variable evaluation, and call argument binding are computed by `Gauges_core` (never calling any `*_upstream` variant).
  - Bases are interned bijectively (`Base.null -> 0`, all others `>= 1`), rejecting `Base.Variable _` bases; `GTop` absorbs `None` fallbacks on mismatched loop stacks or non-natural duplicate loop re-entry; fixes #18 and #19.
- **verified-bitwise ([`./eva_plugins/verified_bitwise/NOTES.md`](./eva_plugins/verified_bitwise/NOTES.md)).**
  - Registers `verified-bitwise` with a `Verified_Offsm` value leaf and `Abstractions.Hooks` reduced product backed by `BitwiseOffsm_core` (`api_ov_reduced_{unop,binop,cast}`, `api_ov_strengthen_v`, `api_bw_*`); eliminates `#41` shift+cast precision loss and achieves `4/4` exact alarm/assertion/statement parity on upstream `bitwise*.{i,c}` tests.
- **verified-multidim ([`./eva_plugins/verified_multidim/NOTES.md`](./eva_plugins/verified_multidim/NOTES.md)).**
  - Registers `verified-multidim` backed by `MultidimGlue_core` + `Multidim_core` (`api_glue_dom_*`, `guard_no_wrap`, `add_index_checked`, referer preservation), falls back to full `ptr_e` evaluation when a `PlusPI` index has no linear symbolic bound, erases whole touched bases in `logic_assign`, and returns `api_glue_cm_top` on recursive `start_call`/`finalize_call` instead of aborting. Eliminates `#24`--`#31` and 2 native crashes.

## 4. Optional `==` fast path

With `DROPIN_FAST_PATH=1`, and only then, each adapter short-circuits two operations:

- `join a b` returns `a` when `a == b`;
- `is_included a b` returns `true` when `a == b`.

Both rest on lattice laws the cores prove for every state: `join x x = x` (idempotence) and `is_included x x = true` (reflexivity). Physical equality implies structural equality in OCaml, so the short-circuit returns the value the core would compute.

No other `==` appears in adapter code (host test `test_physical_equality_only_in_fast_path`), and no `Obj.magic`, `Obj.repr`, `Obj.obj` or `assert false` (`test_adapters_have_no_unsafe_constructs`). The measured effect is reported in [`./README.md`](./README.md).

## 5. Track 2 kernel patch ([`./kernel_patch/verified-kernel.patch`](./kernel_patch/verified-kernel.patch))

- **Scope.** Thirteen upstream files change (`test_kernel_patch_touches_only_expected_files`); everything else of Frama-C master `438c6df4c2` is unchanged.
  - **Library.** `src/kernel/dune` adds the library `frama-c.verified_cores` ([`./kernel_patch/verified_cores.dune`](./kernel_patch/verified_cores.dune)). The library holds the copied extracted cores (`Ival_core`, `Fval_core`, `BuiltinsFloat_core`, `Cvalue_core`, `Offsetmap_core`, `Model_core`) and the shims; `float_shim_stubs.c` is compiled with `-frounding-math`.
  - **`Offsetmap`, `Cvalue.V_Or_Uninitialized`, `Locations`, `Lmap`, `Lmap_bitwise`, and `Base` (`Offsetmap_core` + `Model_core`).** Fixes `V_Offsetmap.update_under` on `Tr_offset.Overlap` (`#5`), `V_Or_Uninitialized.widen` uninit flag preservation (`#6`), `offsetmap.ml:1666` off-by-one `new_node_size` (`#7`), `paste_slice` `Ival.bottom` crash, `Locations.overlaps ~partial:true` (`#12`, via `Model_core_rocq.api_loc_overlaps`), `Lmap_bitwise.is_included` non-bottom default (`#13`), `Lmap.add_binding` multi-base weak update (`#14`), `Lmap_bitwise.add_binding_loc` exactness (`#15`, via `Model_core_rocq.api_lmb_loc_exact`), `Lmap.merge` Top preservation (`#16`), `Lmap.paste_offsetmap` `size = 0` garbled mix (`#17`), and `Base.valid_offset` unaligned validity crash.
  - **`Int_interval`.** The exported `inject_range`, `mem`, `is_included`, `join`, `narrow`/`meet`, `widen`, `complement_under`, `add_singleton_int`, `add`, `neg`, `abs`, `scale`, `mul`, `div`, `ediv`, `c_rem` and `cast` are `Ival_core`'s.
    - The record fields of `Int_interval.t` and `Ival_core_rocq.itv` are the same and share the invariant (`modu > 0`, `0 <= rem < modu`, bounds congruent to `rem`), so the conversions are field copies.
    - The widening thresholds are computed as natively (size limits plus hints) and passed to the core.
    - Native helpers that call these operations inside `int_interval.ml` keep the native versions. The shadowed native definitions stay in the file for reference, under `[@@@warning "-32"]`.
  - **`Int_val` (`Cvalue_core`).** Exported `is_included`, `join` (`Itv/Itv` and non-overflowing `Set/Set`), `narrow`/`meet`, `intersects`, `forward_comp` (fixing `int_val.ml:549` `intersects i2 i2`), `backward_comp_left` (`Rle | Rlt | Rge | Rgt | Req`), `cast_int_to_int` (preserving physical sharing for `Cvalue.V.to_int`), `bitwise_signed_not`, and `bitwise_unsigned_not` delegate to `Cvalue_core_rocq.iv_*` with dynamic `sc = max 1 (small_cardinal_Int ())` (`-eva-ilevel`).
  - **`Ival` (`Ival_core` + `Cvalue_core`).** `backward_mult_int_left` delegates to `Ival_core`; `narrow` on `{0}` vs `Float` delegates to `Cvalue_core_rocq.iv_narrow` (fixing [#8](https://github.com/Harvester57/Frama-C-verification/issues/8)); `cast_int_to_float` (`Single`/`Double` on `Int`) and `cast_int_to_float_inverse` (fixing `ival.ml:260` crash on non-zero `Int`) delegate to `Cvalue_core`; `widen` (non-zero `Int` vs `Float`, `ival.ml:140`) and type-punned `Float` inputs to `add_int`/`neg_int`/`div`/`cast_int_to_int`/`bitwise_signed_not`/`bitwise_unsigned_not` (including [#38](https://github.com/Harvester57/Frama-C-verification/issues/38)) topify cleanly instead of raising `Assert_failure`.
  - **`Fval`.** It now includes `Float_interval.Fc_verified`, the OCaml-float instance in which, for binary32 and binary64:
    - the lattice, the predicates, `neg`/`abs`/`add`/`sub`/`mul`/`div`/`sqrt`, the comparisons, the backward operators and `backward_cast` are `Fval_core`'s;
    - `exp`/`log`/`log10`/`cos`/`sin`/`acos`/`asin`/`atan`/`pow`/`fmod`/`atan2` are `BuiltinsFloat_core`'s, in binary64 only. The C library function is an explicit argument of the verified transformer, and the host libm (OCaml's `Float` functions) is passed, as in [`../builtins-float-verified/TCB_AUDIT.md`](../builtins-float-verified/TCB_AUDIT.md).
    - The representations are the same (an interval with a NaN flag, or NaN alone), so the conversions are constructor copies.
- **Not replaced in Layer 1 (closed in Layer 16 [`./kernel_v11_patch/TCB_AUDIT.md`](./kernel_v11_patch/TCB_AUDIT.md)).**
  - Layer 16 (`kernel_v11_patch`) closes the remaining binary32/binary64 `Fval` ops (`widen_hints`, `forward_cast`, `floor`/`ceil`/`trunc`/`round`, `subdivide`, `bits_of_float{32,64}_list`, `F.{next,prev}_float`, `cast_int_to_float`), the remaining `Int_interval`/`Int_val`/`Ival` ops (`cardinal`, `subdivide`, `reduce_sign`, `reduce_bit`, `scale_div{,_under}`, `scale_rem`, `add_under`, `link`, `Set -> Itv` congruence join, `Rneq` small-set demotion, precise bitwise binary ops, non-zero type-punned `Ival.narrow`, `Ival.intersects`), `Cvalue.V` / `V_Or_Uninitialized` (all 23 flag ops), Option B parametric `Offsetmap` / `Int_Intervals` / `Make_bitwise`, and parametric O(log N) `Locations` / `Lmap` / `Lmap_bitwise` (`72 -> 297` verified operations across all 10 files).
  - Remaining explicit scope boundaries after Layer 16 (`long double` / `Real`, Float32 transcendentals, `Datatype`/pretty-printing, CIL hooks, and `[@@noalloc]` C FFI primitives) are audited in [`./kernel_v11_patch/TCB_AUDIT.md`](./kernel_v11_patch/TCB_AUDIT.md).
- **FPU rounding-mode hygiene.** [`../fval-verified/rocq/float_shim_stubs.c`](../fval-verified/rocq/float_shim_stubs.c) wraps every directed-rounding operation in `enter_round` / `leave_round`.
  - `enter_round` saves `fegetround()` and calls `fesetround` only if the requested mode differs.
  - `leave_round` restores the saved mode before returning.
  - The operands and the result go through `volatile` variables, so the compiler cannot move the operation across `fesetround`.
  - The OCaml result is allocated (`caml_copy_double`) only after the mode is restored, so no OCaml code, and no GC, runs under a non-default mode.
  - Native Frama-C code that changes the mode (`Fval.next_float`/`prev_float`, `Floating_point.set_rounding_mode`) restores `Nearest_even` itself, and the analysis is single-threaded, so the two never interleave.
  - The stubs restore the mode they found rather than forcing `FE_TONEAREST`, which is the right behaviour even if a caller ran them under another mode.
  - The upstream Eva float suite, which exercises directed rounding heavily, gives identical results on every test except the three transcendental precision differences of [`./README.md`](./README.md). That is the empirical check that no rounding mode leaks.

## 6. Measurement harness

- Native and verified runs load the same modules (`dropin_profile.cmxs`, `dropin_common.cmxs` and the adapters); only `-eva-domains` differs.
- Property statuses come from Frama-C's `-report-csv`. Values come from Eva's `[eva:final-states]` output, parsed by [`./eva_plugins/plugin_bench.py`](./eva_plugins/plugin_bench.py). Concrete values come from the four-way gcc/clang ground truth of [`./benchmarks/verify_corpus.sh`](./benchmarks/verify_corpus.sh).
- A crash is a non-zero exit with exit code 125 or a crash marker (case-insensitive) in the output.

## 7. Scope and limitations

- **Unverified glue.** The adapters are unverified OCaml (about 3,000 lines). Their conversions and fallbacks are trusted. The extracted cores are verified against their Rocq models of the native domains, not against Eva's engine.
- **Engine and plumbing stay native.** Eva's engine, Mem_exec, trace partitioning, Cvalue and the evaluation of expressions remain native. Defects located there are not removed by any drop-in: #34 (Mem_exec output bases) and #48 (trace partitioning) still reproduce with `verified-taint`.
- **Not reproduced in whole-program Eva.** #23 (equality union) and #3 (`backward_mult_int_left`) could not be reproduced as whole-program analyses: #23 on this image, #3 at the Eva level. They are shown by the stages' library-level reproducers and by the Track 2 kernel probe.
- **Track 2 base.** Track 2 runs on Frama-C master (`35.0~~dev`), Track 1 on `34.0~beta`. Upstream has no `plugins/eva/tests/slevel` directory; slevel tests live in `value`.
- **Precision costs.** Verified transcendentals (`pow`, `sin`, `cos`) are much less precise than native on some inputs (README), and verified domains lose some precision in documented cases (NOTES section (c)).
