# Formally Verified `RichEngine_core` Prototype (Rocq 9.2 + Upstream CompCert 3.18 `Clight` / `ClightBigstep` + C99 Oracle)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** An abstract interpreter over programs given as composite definitions and functions, whose bodies are typed expressions and structured statements including direct calls and switch, translated to CompCert Clight. An abstract state is bottom or a triple of a temporaries map, a block-indexed memory of typed slices, and an octagon state.
>
> **Central types:** `rexpr` (inductive type, `11` constructors, [`RichEngineApi.v`](./rocq/RichEngineApi.v)); `rstmt` (inductive type, `14` constructors, [`RichEngineApi.v`](./rocq/RichEngineApi.v)); `rcases` (inductive type, `2` constructors, [`RichEngineApi.v`](./rocq/RichEngineApi.v)); `rstate` (inductive type, `2` constructors, [`RichEval.v`](./rocq/RichEval.v)).
>
> **Limits of the model:**
>
> - The statement syntax has no goto or label constructor, and a call names its callee by identifier; there is no call through a function pointer. (`rstmt` in [`RichEngineApi.v`](./rocq/RichEngineApi.v))
> - The program syntax has no global variable: a program is a list of composite definitions, a list of functions and an entry identifier. (`rich_prog` in [`RichEngineApi.v`](./rocq/RichEngineApi.v))
> - The depth of analyzed calls is bounded by a parameter; deeper calls and recursion beyond the bound use a fallback result. (`rt_fun_body` in [`RichTransfer.v`](./rocq/RichTransfer.v))
> - Arguments of the analyzed function are integer intervals. (`rich_next` in [`RichEngineApi.v`](./rocq/RichEngineApi.v))
>
> **Operations:** `18` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). The verified fork holds no module of this stage: its `18` operations are class C (the stage has a differential report; method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*).
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-12` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Isolated formal verification prototype that deepens the verified Eva stack beyond [`Engine_core`](../engine-verified/README.md): a memory that carries pointers and IEEE-754 floats, interprocedural analysis of direct calls with a bounded call depth, precise `switch`, `struct` / `union` field accesses, pointer subtraction and pointer comparisons, and a reduced product of the value state with [`Octagons_core`](../octagons-verified/README.md). The theory `RichEngineVerified` is proved in **Rocq 9.2.0** with **zero `Admitted`** and **zero axioms of its own**, composed on the seven sibling theories ([`Ival_core`](../ival-verified/README.md), [`Fval_core`](../fval-verified/README.md), [`Offsetmap_core`](../offsetmap-verified/README.md), [`Cvalue_core`](../cvalue-verified/README.md), [`Octagons_core`](../octagons-verified/README.md), [`Model_core`](../model-verified/README.md), [`Engine_core`](../engine-verified/README.md)) without editing them, and proved sound against upstream **CompCert `3.18`** `compcert.cfrontend.Clight` and `compcert.cfrontend.ClightBigstep` up to whole-program executions (`bigstep_program_terminates`), with zero manual Clight mirrors. It is extracted to native **OCaml 5.5.2** with the three audited shims of [`../fval-verified/rocq/`](../fval-verified/README.md) (byte-identical copies), and validated against live **Frama-C 34.0~beta** Eva, with and without the octagon domain, and a 4-way C99 `gcc`/`clang` oracle, with zero modifications to Frama-C itself.

---

## File Index

- **Verification image:** [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) (`rich-engine-rocq:local`; layers before `LABEL` byte-identical to [`../engine-verified/docker/Dockerfile.rocq`](../engine-verified/docker/Dockerfile.rocq), so every layer is a Docker cache hit)
- **Rocq formalization and proofs** (`7,541` LoC in ten files, `338` proved statements = `104` Theorems + `234` Lemmas; the figures are those of [`./rocq/rocq_report.json`](./rocq/rocq_report.json), written by [`./rocq/verify.sh`](./rocq/verify.sh) and compared with the sources by the host tests):
  - [`./rocq/dune`](./rocq/dune), [`./rocq/dune-project`](./rocq/dune-project): theory `RichEngineVerified` depending on `Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified OctagonsVerified ModelVerified EngineVerified`
  - [`./rocq/RichMemTypes.v`](./rocq/RichMemTypes.v): typed cells, abstract values with a definedness flag, concretizations against `Mem.mem`, byte-level facts for pointer and float cells (`506` LoC, `6` Theorems, `37` Lemmas)
  - [`./rocq/RichOffsetmap.v`](./rocq/RichOffsetmap.v): per-block map of typed slices: find, strong and weak update, slice copy (`rom_copy_slice`), join, widening, narrowing, inclusion, marking of escaping pointers (`936` LoC, `19` Theorems, `28` Lemmas)
  - [`./rocq/RichModel.v`](./rocq/RichModel.v): the memory: load, store, kill, composite slice copy (`rm_copy_slice`), access check, frame allocation and release, lattice including narrowing (`973` LoC, `24` Theorems, `23` Lemmas)
  - [`./rocq/OctProduct.v`](./rocq/OctProduct.v): reduced product of the temporaries with an octagon: push, pull, assignment (including `x = x + 0` identity), guard, `x + y` / `x - y` relational evaluation (`op_eval_add`, `op_eval_sub`), join, widening, narrowing, inclusion (`830` LoC, `16` Theorems, `32` Lemmas)
  - [`./rocq/RichEval.v`](./rocq/RichEval.v): abstract evaluation of `Clight.expr` and lvalues, including `Efield`, pointer subtraction and pointer comparisons, and octagon-refined `x + y` / `x - y` (`803` LoC, `4` Theorems, `21` Lemmas)
  - [`./rocq/RichTransfer.v`](./rocq/RichTransfer.v): statements, slice-preserving composite copy, loop fixpoints with widening and descending narrowing (`rstate_narrow`), `Sswitch`, `Scall` with call-depth fuel, function bodies (`2,046` LoC, `7` Theorems, `87` Lemmas)
  - [`./rocq/RichEngineApi.v`](./rocq/RichEngineApi.v): the non-dependent `RICH_ENGINE_CORE` API over an own AST translated to Clight, `rich_exported_ops := 12` (`499` LoC, `6` Theorems, `3` Lemmas)
  - [`./rocq/RichClightBridge.v`](./rocq/RichClightBridge.v): end-to-end soundness and no-alarm progress theorems against `Clight.eval_expr`, `Clight.eval_lvalue`, `ClightBigstep.exec_stmt`, `ClightBigstep.eval_funcall` and `bigstep_program_terminates` (`460` LoC, `15` Theorems, `3` Lemmas)
  - [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v): seven `trap_*` theorems on CompCert semantics that justify design choices; no Frama-C defect witness, because the campaign found none (`90` LoC, `7` Theorems)
  - [`./rocq/Extract.v`](./rocq/Extract.v): `Print Assumptions` on every theorem and the extraction directives (`398` LoC)
- **Shims, extracted OCaml and verification driver:**
  - [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), [`./rocq/float_shim.ml`](./rocq/float_shim.ml), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c): byte-identical to the files of [`../fval-verified/rocq/`](../fval-verified/README.md)
  - [`./rocq/extracted/rich_engine_core_rocq.ml`](./rocq/extracted/rich_engine_core_rocq.ml) (`15,037` LoC), [`./rocq/extracted/rich_engine_core_rocq.mli`](./rocq/extracted/rich_engine_core_rocq.mli) (`3,613` LoC)
  - [`./rocq/verify.sh`](./rocq/verify.sh) (6 gates), [`./rocq/rocq_report.json`](./rocq/rocq_report.json)
- **Differential harness and C99 oracle:** [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/c99_rich_engine_oracle.c`](./diff/c99_rich_engine_oracle.c) (`67` programs, generated by the probe and committed), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json)
- **Trusted computing base audit:** [`./TCB_AUDIT.md`](./TCB_AUDIT.md)
- **Host and Docker test suite:** [`./tests/test_rich_engine_verified.py`](./tests/test_rich_engine_verified.py)
- **Plan:** [`../docs/PLAN_RICH_ENGINE_VERIFIED.md`](../docs/PLAN_RICH_ENGINE_VERIFIED.md)
- **Reference Frama-C container:** `framac-analysis:latest` (override via `FRAMAC_IMAGE`; Frama-C `34.0~beta`, OCaml `5.5.2`)

---

## Scope (`RICH_ENGINE_CORE`, 12 Exported Operations)

The extracted module works on its own AST: types `rtype` (integers, `float`, `double`, pointers, arrays, `void`, `struct`, `union`), expressions `rexpr`, statements `rstmt` (with `RScall` and `RSswitch`), functions `rich_fun`, composites `rich_comp` and programs `rich_prog`. The translators `rtype_to_clight`, `rexpr_to_clight` and `rstmt_to_clight` are Rocq definitions, and every theorem is stated through them on the resulting Clight program.

- **Analysis (2):** `rich_analyze` (one function from abstract arguments), `rich_main` (the program entry point)
- **Result observables (5):** `rich_ret_obs`, `rich_ret_signed`, `rich_ret_defined`, `rich_no_return`, `rich_mem_top`
- **Alarm observables (5):** `rich_alarms`, `rich_alarms_all_but`, `rich_alarm_key_site`, `rich_alarm_key_kind`, `rich_alarm_kinds`

The parameters `rich_params` are the widening hints, the number of loop iterations before the top fallback (`rq_iter`), the number of plain joins before widening (`rq_delay`) and the call depth (`rq_depth`).

---

## What Is New Against `Engine_core`

1. **Pointer and float cells.** A cell holds an integer interval, a set of pointers (base and offset interval) or a float interval, with its chunk. `Engine_core` answers top for float loads and for most 64-bit loads.
2. **Calls.** A direct call to a function of the program is analyzed by descending into its body with the abstract arguments; locals are allocated at entry and released at exit, and pointers to released locals are marked. The descent stops at depth `rq_depth`, where the call is answered by the top fallback (top memory, top result, all alarms). Recursion is therefore analyzed precisely up to the bound and soundly beyond it.
3. **Switch.** The cases selected by the abstract scrutinee are joined, with fall-through from one case to the next.
4. **Composites.** `Efield` on `struct` and `union` types, with the layout of CompCert's `composite_env` (`build_composite_env`), and slice-preserving composite copy (`rm_copy_slice` / `rom_copy_slice`) for struct-to-struct assignments.
5. **Pointer arithmetic.** `p - q` for two pointers into one block; `==`, `!=`, `<`, `<=`, `>`, `>=` between pointers when the answer is determined.
6. **Octagon and narrowing.** The temporaries of a function are paired with an octagon. Guards that compare two temporaries constrain it, assignments `x = y + c` and `x = y - c` update it when the value is known not to wrap (with `x = x + 0` handled as an identity so loops stabilize without losing relations), `x + y` and `x - y` expressions are refined via `op_eval_add` / `op_eval_sub`, it is pulled back into the intervals after guards and at loop heads, and loops run a descending narrowing phase (`rstate_narrow`) after widening.

---

## What the Theorems Claim (and Do Not Claim)

- **`rich_main_sound`** ([`./rocq/RichClightBridge.v`](./rocq/RichClightBridge.v)): for every Clight program `p` built from a `rich_prog` (`rich_program_of`; `rich_program_exists` shows that one exists whenever the composites are consistent and the names are distinct), if `bigstep_program_terminates function_entry2 p t r` then `r` belongs to the result of `rich_main`. `rich_main_obs_sound` restates it on the plain-data observable `rich_ret_obs`. `rich_analyze_sound` and `rich_eval_funcall_sound` are the same statement for one function and abstract arguments; `rich_exec_stmt_sound`, `rich_eval_expr_sound`, `rich_eval_lvalue_sound` are the statement- and expression-level forms.
- **Terminating executions only.** `ClightBigstep` derivations exist only for executions that terminate without undefined behaviour. Nothing is claimed for diverging or stuck executions.
- **No-alarm progress theorems.** [`./rocq/RichClightBridge.v`](./rocq/RichClightBridge.v) proves five expression- and assignment-level progress ("no alarm implies defined") theorems: `rich_eval_expr_no_alarm_progress_div` (32/64-bit division and modulo), `rich_eval_expr_no_alarm_progress_shift` (32/64-bit shifts), `rich_eval_expr_no_alarm_progress_load` (`By_value` memory loads under alignment and non-wrapping offset), and `rich_exec_assign_no_alarm_progress` / `rich_exec_assign_only_true_progress` (`By_value` memory stores under alignment and non-wrapping offset), alongside the definedness flag (`rich_eval_expr_defined`: a value flagged defined is not `Vundef`). Whole-statement / whole-program progress ("no alarm implies no undefined behaviour anywhere") is not proved.
- **Convergence is not proved.** Loops and call descent are bounded by fuel; an exhausted fuel gives the top fallback.
- **The octagon does not cross calls.** It is local to one function activation and paired with temporaries rather than memory cells.

---

## Summary of Verified Results

| Verification Layer | Result | Key Metric |
| :--- | :--- | :--- |
| **Rocq 9.2.0 proof suite** | PASS | `104` Theorems and `234` Lemmas, `338` proved statements, `7,541` LoC; isolated dune build of the seven sibling theories and `RichEngineVerified`; **`0` `Admitted`**, **`0` own axioms** |
| **`Print Assumptions` audit** | PASS | Every `Theorem` is audited: `34` `Closed under the global context`, `58` depending only on the 4 standard `Stdlib.Reals` axioms, `12` depending on those plus `Events.external_functions_sem` and `Events.inline_assembly_sem`, which CompCert `3.18` itself declares |
| **Extraction and OCaml 5.5.2 build** | PASS | **`0` `Obj.magic`**, **`0` `assert false`**, **`0` `==`**, **`0` mutable refs**; the fresh extraction is byte-identical to the committed files; interface and smoke checks |
| **Soundness against real executions** | PASS | `187` programs (`67` oracle programs and `120` seeded snippets), `1,445` concrete results from binaries that agree across `gcc -O2/-O0` and `clang -O2/-O0`: **`0` outside the result of `RichEngine_core`**, `0` outside the result of Frama-C |
| **Frama-C defects** | none found | `known_bugs` of [`./diff/diff_report.json`](./diff/diff_report.json) is empty |

---

## Precision

Measured by [`./diff/run_diff.sh`](./diff/run_diff.sh) (`DIFF_SEED=42`, `120` snippets, `rq_iter = 60`, `rq_delay = 12`, `rq_depth = 8`) on the returned value of the entry function of each of the `187` programs.

| Compared with | Equal | `RichEngine_core` more precise | Other more precise | Incomparable |
| :--- | ---: | ---: | ---: | ---: |
| **Frama-C `-eva`** | 161 | 7 | 19 | 0 |
| **Frama-C `-eva -eva-domains octagon -eva-octagon-through-calls`** | 162 | 3 | 22 | 0 |
| **`Engine_core`** (the `102` programs it can express) | 84 | 18 | 0 | 0 |

- **Gains over `Engine_core`.** Of the `187` programs, `85` are not expressible in the `Engine_core` AST (`48` use a call, `32` a `switch`, `5` a composite type including `struct_copy`). On the `102` others `RichEngine_core` is more precise on `18`: float cells (`double_cell`: `[7..7]` against top), pointer cells (`ptr_in_cell`: `[11..11]` against top), pointer subtraction (`psub_range`: `[2..5]` against top), pointer comparisons (`pcmp_eq_distinct`: `[0..0]` against `[0..1]`), and the octagon (`oct_guard_lt`: `[0..4]` against `[0..9]`, `oct_diff`: `[0..10]` against `[-9..10]`, `oct_sub_const`: `[3..3]` against `[-7..13]`, `oct_loop_add_zero`: `[0..4]` against `[0..9]`). The full list is `precision_gains_over_engine_core.gains` in the report. `Engine_core` is more precise on none (`engine_core_more_precise_programs` is empty).
- **Against Eva.** `RichEngine_core` is more precise than the default Eva run on `7` programs (including `recursion_fact`, `oct_guard_lt`, `oct_diff`, `oct_sub_const`, `oct_loop_add_zero`, and `loop_narrow_bound` where descending narrowing recovers `[50..50]`), and matches the octagon run on `oct_guard_lt`, `oct_diff`, `oct_sub_const` and `oct_loop_add_zero`. On `recursion_fact` (`[1..120]`), recursion is unrolled within the call depth whereas Eva ran with its default `-eva-unroll-recursive-calls 0`, generated an assigns clause for the recursive call and answered the whole range with an overflow alarm.
- **Where `RichEngine_core` is LESS precise** (catalogued as `precision_gap_of_rich_engine_core` in `defect_catalog`):
  - loop accumulators that may overflow are the whole type range, because Clight wraps and Eva continues with the non-wrapped interval after its alarm (`for_sum`, `loop_long`, `nested_loops`, `call_in_loop`, `overflow_maybe`);
  - a cell that may still be uninitialized reads as top, because Clight returns `Vundef` where Eva raises its initialization alarm and continues with the initialized values; an array that is only filled by a loop therefore reads back as top (`array_loop_fill`, `array_ptr_walk`, `uninit_maybe`). When the array is initialized before the loop, the weak updates give `[0..6]` on the variant of `array_loop_fill`, as Eva does (checked on the extracted code, not part of the corpus);
  - after an access that may be out of bounds the result is top, where Eva continues with the reduced state (`index_maybe_oob`);
  - pointer guards do not reduce and `p != NULL` is `[0..1]` (`pcmp_null`, `pcmp_guard`);
  - the octagon run of Eva is more precise on `oct_copy_shift` (where `t1` is not pushed into the octagon before `t2 = t1 + 3`);
  - recursion deeper than the call depth is the top fallback (`recursion_deep`).
- **Alarm classes.** On `172` programs both analyzers report the same classes or none; `RichEngine_core` reports more classes on `13` (for example a pointer-comparison or float-to-integer class that Eva discharges) and the all-alarms fallback on `1` (`recursion_deep`); Eva reports a class that `RichEngine_core` does not on `1` (`recursion_fact`, the overflow alarm of its imprecise recursion). The inputs of the concrete runs are free of undefined behaviour, so these differences are false alarms of one side, not missed errors.

---

## Frama-C 34.0~beta Findings

None. No concrete result fell outside the result of Frama-C in either configuration, and no crash was observed. [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) therefore has no `WITNESS` line. Its seven theorems are counterexamples, on upstream CompCert definitions, to shortcuts that an engine of this kind could take: `trap_psub_distinct_blocks`, `trap_ptr_eq_dangling`, `trap_ptr_lt_distinct_blocks`, `trap_switch_fallthrough`, `trap_undef_temp`, `trap_freed_frame_load` and `trap_signed_wrap`.

---

## Reproducible Commands (Windows PowerShell)

All offline Docker runs use `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (no `-v` bind mounts). `verify.sh` needs the seven sibling `rocq/` directories next to `rich-engine-verified/`, and the passed [`./diff/diff_report.json`](./diff/diff_report.json).

### 1. Build the Verification Image (One-Time)

```powershell
docker build -f rich-engine-verified/docker/Dockerfile.rocq -t rich-engine-rocq:local rich-engine-verified
```

### 2. Replay the Proofs Offline

```powershell
$stage = Join-Path $env:TEMP "rich-engine-stage"
Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
New-Item -ItemType Directory $stage | Out-Null
Copy-Item -Recurse rich-engine-verified "$stage/rich-engine-verified"
foreach ($d in "ival", "fval", "offsetmap", "cvalue", "octagons", "model", "engine") {
  New-Item -ItemType Directory -Force "$stage/$d-verified" | Out-Null
  Copy-Item -Recurse "$d-verified/rocq" "$stage/$d-verified/rocq"
}
$cid = docker create --network=none --entrypoint bash rich-engine-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/rich-engine-verified/rocq && bash verify.sh"
try {
  docker cp "$stage/." "${cid}:/tmp/src"
  docker start -a $cid
} finally {
  docker rm -f $cid | Out-Null
}
```

### 3. Host Unit Tests, Linters and Offline Docker Integration Tests

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest rich-engine-verified/tests -n auto
python -m ruff check rich-engine-verified/tests
python -m ruff format --check rich-engine-verified/tests
python -m mypy rich-engine-verified/tests

# Replays rocq/verify.sh in rich-engine-rocq:local and diff/run_diff.sh in framac-analysis:latest via docker cp:
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest rich-engine-verified/tests -n 2
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

---

## Limitations

1. **Terminating, UB-free executions only**, and progress is proved at the expression and assignment level (`div`/`mod`, shifts, loads, stores), not for whole-program executions (see above).
2. **Program shape.** The API AST has no global variables; `main` returns `int`; the arguments of `rich_analyze` are integer intervals; indirect calls, calls to functions outside the program, `Sbuiltin`, `Slabel` and `Sgoto` go to the top fallback; function entry is CompCert's `function_entry2` (parameters are temporaries).
3. **Memory.** Cells are chunk-granular: a load whose chunk does not match the stored cells is top. Alignment is not tracked.
4. **Octagon.** The product is between the octagon and the temporaries of a function, not between the octagon and the memory `RichModel`: no reduction reads or refines a memory cell, so a relation between two variables held in memory is not tracked. It is local to one function activation and fed only by `y + c` / `y - c` assignments and comparisons of temporaries.
5. **Fuel.** Loop iteration and call descent are bounded; convergence is not proved. When the octagon invariant search fails to stabilize within fuel, `loop_inv` falls back to a second search with the octagon forgotten before falling to top.
6. **Probe and printer are unverified.** [`./diff/diff_probe.ml`](./diff/diff_probe.ml) prints the ASTs as C; nothing proves that the printed C and the Clight translation agree. The 4-way compiled results and the probe's own interpreter (`903` cross-checks on the snippets) guard against a wrong printer, but only on the tested inputs.
7. **Not integrated into Frama-C.** The extracted module is exercised in isolation.

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for the axiom audit, the shim and extraction review, and the oracle and probe audit.
