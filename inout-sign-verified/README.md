# `InoutSign_core`: Formally Verified Model of the Eva Inout and Sign Domains

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A sign value is a record of three booleans (may be positive, zero, negative) with forward transfer functions; the sign domain state is a Patricia tree from variable keys to values. The inout state is a record of four memory zones (over-approximated outputs and inputs, sure outputs, operational inputs), and hash-consed expressions are a mutually inductive expression and lvalue syntax.
>
> **Central types:** `sign` (record, `3` fields, [`SignValue.v`](./rocq/SignValue.v)); `inout` (record, `4` fields, [`InoutDomain.v`](./rocq/InoutDomain.v)); `exp` (inductive type, `7` constructors, [`HcexprsSpec.v`](./rocq/HcexprsSpec.v)); `lval` (inductive type, `3` constructors, [`HcexprsSpec.v`](./rocq/HcexprsSpec.v)).
>
> **Limits of the model:**
>
> - The inout transfer functions take the input and output zones of a statement as arguments; they do not read expressions or statements. (`api_io_assign` in [`InoutSignApi.v`](./rocq/InoutSignApi.v))
> - The sign-domain memory binds a base to one value and the concrete memory maps a base to at most one integer; an access is precise only at offset zero with the size of the variable. (`precise_access` in [`SimpleMemory.v`](./rocq/SimpleMemory.v))
> - In the hash-consed expression type, binary operators other than plus, minus and multiplication share one tagged constructor, and constant kinds and cast types are integer tags. (`binop` in [`HcexprsSpec.v`](./rocq/HcexprsSpec.v))
> - In the sign transfer functions, non-integer scalar types are one catch-all constructor. (`scalar_typ` in [`SignValue.v`](./rocq/SignValue.v))
>
> **Operations:** `106` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `7` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `5` class A1, `5` class A2, `17` class B, `72` class C; `7` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `4` of the operations that analyses call received the same arguments in every counted call. Analyses also call `6` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-14` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

`InoutSign_core` is a Rocq `9.2.0` model and verified implementation of the last sequential built-in Eva domains of Frama-C `34.0~beta` and of the simple-domain infrastructure they share:

- the sign lattice and its transfer functions (`kernel_base/services/abstract_interp/sign_val.ml`, `plugins/eva/src/values/sign_value.ml`, `-eva-domains sign` through `plugins/eva/src/domains/sign_domain.ml`);
- the generic non-relational variable-to-value memory (`plugins/eva/src/domains/simple_memory.ml`) behind `Sign_domain` and the `Simpler_domains` interfaces (`plugins/eva/src/domains/simpler_domains.ml`);
- the inout domain (`plugins/eva/src/domains/inout_domain.ml`, `-eva-domains inout`): over-approximated outputs and inputs, sure outputs and operational inputs;
- the hash-consed expressions of `plugins/eva/src/domains/hcexprs.ml`, shared by the `Equality`, `Symbolic_locs` and `Octagons` domains.

The model is composed read-only over six sibling verified theories (`HptmapVerified`, `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`; the sign memory uses `HptmapVerified` canonical Patricia trees/sets and the inout zones are `ModelVerified.MemoryZone` zones) and bridged directly to upstream CompCert `3.18` with zero manual mirrors.

The figures below come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (written by [`./rocq/verify.sh`](./rocq/verify.sh)) and [`./diff/diff_report.json`](./diff/diff_report.json) (written by [`./diff/run_diff.sh`](./diff/run_diff.sh)); [`./tests/test_inout_sign_verified.py`](./tests/test_inout_sign_verified.py) checks them against both reports.

---

## File Index

| File | Role |
| :--- | :--- |
| [`./rocq/SignValue.v`](./rocq/SignValue.v) | Three-bit sign lattice (`gamma` on `Z`), every forward operator of `Sign_val` / `Sign_value`, `rewrap_integer`, `forward_cast`, `assume_non_zero`, backward comparisons, and the reduced product with the Cvalue `Ival` (`sign_of_ival`, `reduce_product`) |
| [`./rocq/SimpleMemory.v`](./rocq/SimpleMemory.v) | Generic `Make_Memory` / `Make_Domain` over a leaf lattice (`vops`, `vsound`), backed by `HptmapVerified` canonical big-endian Patricia trees (`ptree`) and sets (`pset`) with parametric O(1) `fast_eq` / `val_fast_eq` subtree short-circuiting and pure `intern` (`*_hc`) hooks: strong and weak `add`, `find`, `remove` (with the uncaught `Error_Top`), lattice (`join`, `widen`, `is_included`, `narrow`), recursion (`replace_key`, withdrawal), shape-based Mem_exec `filter` / `overwrite` / `reuse`; instantiated with signs |
| [`./rocq/SignCexp.v`](./rocq/SignCexp.v) | Verified adapter-side sign code/comparison, constant/unop dispatch, valuation entry fold, assignment, and recursive call start/finalize dispatch (`16` closed theorems) powering the shrunk `verified_sign.ml` adapter (`489 -> 248` LoC) |
| [`./rocq/InoutDomain.v`](./rocq/InoutDomain.v) | Inout states on `MemoryZone` zones, concrete access traces (`gamma_io`, `op_in`), lattice, `catenate`, assignments and conditions, scopes, calls (upstream and fixed), recursion renaming, entry state |
| [`./rocq/HcexprsSpec.v`](./rocq/HcexprsSpec.v) | Fragment of `Eva_ast` expressions, upstream and fixed structural equality, hash-consing, concrete evaluation (CompCert `Floats.Float.mul` on doubles), dependency frame, `syntactic_lvalues`, `replace` |
| [`./rocq/InoutSignApi.v`](./rocq/InoutSignApi.v) | `INOUT_SIGN_CORE` API (`113` `api_*` values) and `8` API-level theorems |
| [`./rocq/InoutSignCompCertBridge.v`](./rocq/InoutSignCompCertBridge.v) | Bridge to CompCert `3.18` (`Integers`, `Values`, `Memory`, `Ctypes`, `Cop`, `Clight`, `ClightBigstep`) |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | `7` catalogued witnesses (`4` live bugs, `1` precondition, `1` latent design defect, `1` rejected candidate) |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for every theorem (`228`/`228`), OCaml extraction directives, extraction of the `42` values Frama-C names (`inout_sign_core_rocq`) |
| [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) | The same directives, extraction of the `127` roots the differential harness runs (`inout_sign_diff_rocq`) |
| [`./rocq/extracted/inout_sign_core_rocq.ml`](./rocq/extracted/inout_sign_core_rocq.ml), [`./rocq/extracted/inout_sign_core_rocq.mli`](./rocq/extracted/inout_sign_core_rocq.mli) | Committed extraction of `Extract.v`, the module Frama-C links (`1,958` and `666` lines) |
| [`./rocq/extracted/inout_sign_diff_rocq.ml`](./rocq/extracted/inout_sign_diff_rocq.ml), [`./rocq/extracted/inout_sign_diff_rocq.mli`](./rocq/extracted/inout_sign_diff_rocq.mli) | Committed extraction of `ExtractDiff.v`, the module the differential harness links (`3,473` and `1,099` lines) |
| [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) | Zarith shim, byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) |
| [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json) | Six-gate offline verification and its report |
| [`./diff/c99_inout_sign_oracle.c`](./diff/c99_inout_sign_oracle.c) | C99 oracle (`2,777` lines) |
| [`./diff/diff_driver.py`](./diff/diff_driver.py), [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json) | Differential suite (Parts A to E) and its report |
| [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) | Image `inout-sign-rocq:local` (layers before `LABEL` byte-identical to [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq)) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base audit |
| [`../docs/PLAN_INOUT_SIGN_VERIFIED.md`](../docs/PLAN_INOUT_SIGN_VERIFIED.md) | Architecture and verification plan (completed) |

There are `10` `.v` files: `8` proof files, `Extract.v` and `ExtractDiff.v`.

[`./rocq/InoutSignApi.v`](./rocq/InoutSignApi.v) exports `113` `api_*` values. [`./rocq/Extract.v`](./rocq/Extract.v) extracts the `42` values that Frama-C names to `inout_sign_core_rocq`: `28` of these operations, the `12` `SignValue` functions and constants that the verified-sign adapter (`dropin-integration/eva_plugins/verified_sign/verified_sign.ml`) calls directly (`s_top`, `s_zerov`, `sign_eqb`, `s_is_included`, `s_join`, `s_narrow`, `inject_int`, `forward_binop`, `rewrap_integer`, `forward_cast`, `assume_non_zero`, `backward_binop`), and the `OffsetmapVerified` functions `IntIntervals.insert_itv` and `IntIntervals.itv_of_list` that `plugins/eva/src/domains/inout_domain.ml` calls (as patched by `dropin-integration/eva_tail_v10_patch/patches/inout_domain_v10.patch`). [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) extracts all `113` operations and the same `14` functions (`127` roots), which the differential harness runs, to `inout_sign_diff_rocq` under the same directives. Every definition of `inout_sign_core_rocq` appears verbatim in `inout_sign_diff_rocq` (gate 4 of `verify.sh`).

---

## What the Theorems Claim (and Do Not Claim)

**Claimed.**

- Signs: soundness on mathematical integers of every forward operator (`plus_sound`, `minus_sound`, `mul_sound`, `cdiv_sound`, `cmod_sound`, `bitwise_and_sound`, `bitwise_or_sound`, `bitwise_xor_sound`, `logical_and_sound`, `logical_or_sound`, `neg_unop_sound`, `bitwise_not_signed_sound`, `bitwise_not_unsigned_sound`, `logical_not_sound`), of `forward_binop` (`forward_binop_sound`), of wrapping and casts (`rewrap_integer_sound`, `forward_cast_sound`), of `assume_non_zero`, of the backward reductions (`backward_comp_right_sound`, `backward_binop_sound`), of the lattice, and of the reduced product with the Cvalue `Ival` (`sign_of_ival_sound`, `reduce_product_sound`).
- Memory: `sm_add_sound` (strong update on an exact precise location, weak update otherwise, removal of imprecise bases, top on `Error_Top`), `sm_find_loc_sound`, `sm_remove_loc_sound`, the lattice (`sm_join_sound_l` / `r`, `sm_narrow_sound`, `sm_is_included_sound`), recursion (`sm_start_recursive_call_sound`, `sm_finalize_recursive_call_sound`), Mem_exec (`sm_reuse_sound`), scopes, for any leaf lattice satisfying `vsound` and for signs (`sign_vsound`).
- Inout: `catenate_sound`, `io_assign_sound`, `io_assume_sound`, `io_join_sound_l` / `r`, `io_narrow_sound`, `io_is_included_sound`, `io_remove_variables_sound`, `io_rename_sound`, `io_finalize_call_fixed_sound`, `io_finalize_call_fixed_rec_sound`, `io_finalize_call_fixed_no_copies`, `io_entry_state_fixed_sound`, against concrete access traces.
- Hcexprs: `exp_eqb_fixed_eq`, `hashcons_fixed_satisfies_spec`, `hcexprs_deps_frame` (an expression only depends on its dependency cells), `replace_fixed_sound`, `syntactic_lvalues_complete`.
- CompCert `3.18`: the signed view of `Int.add/sub/mul/neg/and/or/xor/not/divs` (`signed_and`, `signed_or`, `signed_xor`, `signed_not`, `signed_add`, ...) and the `Cop` transfer theorems `bridge_sign_add`, `bridge_sign_sub`, `bridge_sign_mul`, `bridge_sign_and`, `bridge_sign_or`, `bridge_sign_xor`, `bridge_sign_notint`, `bridge_sign_neg`, `bridge_sign_notbool`, `bridge_sign_divs`, `bridge_sign_backward_cmp`, `bridge_sign_cast_uchar`; the memory theorems `bridge_store_write_rel`, `bridge_sign_store`, `bridge_sign_load`, `bridge_sign_free`, `bridge_sign_exec_assign_const` (`ClightBigstep.exec_stmt`); the inout theorems `bridge_inout_assign_frame`, `bridge_inout_assign_outputs`, `bridge_inout_assign_sure_output`, `bridge_eval_expr_reads`, `bridge_eval_exprlist_reads` (arguments of `exec_Scall`), `bridge_exec_stmt_frame` and `bridge_exec_stmt_outputs` over the assignment/sequence/conditional/loop fragment of `exec_stmt`.

**Not claimed.**

- Nothing is proved directly about Frama-C's OCaml implementation; agreement is tested differentially (Part D compares the installed `Sign_val` and `Eva__Sign_value` with the extracted model on every input).
- The inout traces are traces of bit accesses: their link to Clight is the frame and read theorems above, on `int` variables, not a full trace semantics of `ClightBigstep` (no theorem over `eval_funcall`).
- No completeness, optimality or termination of widening.
- **Axioms.** `197` theorems are closed under the global context; `25` use the 4 standard `Stdlib.Reals` axioms that the Flocq-based CompCert floats and integers bring in, `6` bridge theorems also the CompCert `Events` parameters. There is no custom axiom.

---

## Summary of Verified Results

| Item | Value |
| :--- | :--- |
| Theorems / lemmas | `228` / `112` |
| `Print Assumptions` audited | `228` / `228` (`197` closed, `25` Reals-only, `6` Reals + CompCert `Events`) |
| Rocq lines | `5,658` |
| Exported values | `127` roots of `ExtractDiff.v` (the `113` `api_*` values and the `14` functions above), of which `42` are the roots of `Extract.v` |
| `Admitted` / custom axioms | `0` / `0` |
| Extracted OCaml | `inout_sign_core_rocq` (what Frama-C links): the `42` roots of `Extract.v`, `1,958`-line `.ml`, `666`-line `.mli`; `inout_sign_diff_rocq` (what the differential harness links): the `127` roots of `ExtractDiff.v`, `3,473`-line `.ml`, `1,099`-line `.mli`; the same `111` directives, every block of the first module verbatim in the second; `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable references; byte-identical to a fresh extraction |
| Negative witnesses | `7` (`4` confirmed live) |

---

## Live Defects (Frama-C `34.0~beta`)

| Defect | Issue | Witness |
| :--- | :--- | :--- |
| The inout domain drops the reads of call arguments and of the function pointer | [#114](https://github.com/Harvester57/Frama-C-verification/issues/114) | `refute_inout_call_args` |
| The inout domain ignores the recursion substitution: `\copy<l>[n]` bases among `main`'s sure outputs | [#115](https://github.com/Harvester57/Frama-C-verification/issues/115) | `refute_inout_recursive_copies` |
| Non-constant global initializers become sure outputs of the entry point | [#116](https://github.com/Harvester57/Frama-C-verification/issues/116) | `refute_inout_entry_initializers` |
| `Hcexprs` hash-conses `a * -0.` and `a * -(-0.)` to one HCE; the Equality domain proves a true assertion invalid | [#117](https://github.com/Harvester57/Frama-C-verification/issues/117) | `refute_hcexprs_signed_zero` |

Model-only entries of [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v): `precond_sm_finalize_collision` (`disjoint_union` of `finalize_recursive_call` aborts when the callee still binds a withdrawn variable, which leave_scope rules out), `design_sm_remove_top` (`Make_Memory.remove` does not catch `Error_Top`; no live location reached it), `cand_logical_or_precision` (`logical_or` keeps zero whenever its left operand may be zero: imprecise, sound).

---

## Differential Suite

- **Part A.** The oracle is built with gcc and clang at `-O2` and `-O0` (byte-identical, `2,777` lines) and under ASan/UBSan.
- **Part B.** `4` live reproducers, each with a control: all reproduce, every control is sound.
- **Part C.** `40` sign snippets (`240` assertions true on the concrete run, every concretely taken branch reached: `0` invalid, `0` dead) and `40` inout snippets compared with their concrete read/write traces: `30` sound, the `10` others all explained by the call-argument defect (`0` unexplained).
- **Part D.** The installed `Sign_val` operators and the `Eva__Sign_value` forward, backward, lattice, cast and rewrap functions agree with the extracted model on every sign value and every operator; `Eva__Hcexprs.HCE` identifies the two binary64 zeros.
- **Part E.** The extracted model (`Inout_sign_diff_rocq`, which holds every definition of `Inout_sign_core_rocq`, the module Frama-C links) replays every oracle line (`2,678` binary, `39` unary, `39` cast, `13` unsigned wrap): all sound; the upstream equality conflates `8`/`8` zero products with distinct results, the fixed one `0`; the fixed inout model is sound on `40`/`40` snippet traces, the upstream one on `30`/`40`.

---

## Reproducing

```sh
docker build -f inout-sign-verified/docker/Dockerfile.rocq -t inout-sign-rocq:local inout-sign-verified/docker
# then, in an offline container holding the sibling theories:
bash inout-sign-verified/rocq/verify.sh
# in an offline framac-analysis:latest container:
bash inout-sign-verified/diff/run_diff.sh
```
