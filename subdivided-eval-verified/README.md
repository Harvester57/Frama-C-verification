# Formally Verified `SubdividedEval_core` Prototype (Rocq 9.2 + Upstream CompCert 3.18 `Clight` + C99 Oracle)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** Splitting of an abstract value into two halves, enumeration of its elements, and a budgeted loop that re-evaluates an expression through a supplied evaluation function on split hypotheses, collecting a value, an alarm set and the hypotheses per disjunct. One instance runs the loop on the expression syntax of the sibling engine stage.
>
> **Central types:** `subdiv_disjunct` (record, `3` fields, [`SubdivEval.v`](./rocq/SubdivEval.v)); `lval_occ` (record, `3` fields, [`SubdivEval.v`](./rocq/SubdivEval.v)); `cval` (inductive type, `2` constructors, [`CvalTypes.v`](../cvalue-verified/rocq/CvalTypes.v)); `mini_expr` (inductive type, `11` constructors, [`EngineApi.v`](../engine-verified/rocq/EngineApi.v)).
>
> **Limits of the model:**
>
> - The generic loop receives the expression evaluator as a function from a list of abstract values to a disjunct; it does not inspect expression syntax. (`api_subdiv_evaluate` in [`SubdivApi.v`](./rocq/SubdivApi.v))
> - An lvalue occurrence is an identifier with a volatility flag and a singleton-location flag; the lvalue itself is not modelled. (`lval_occ` in [`SubdivEval.v`](./rocq/SubdivEval.v))
> - In the expression instance only temporaries are collected as subdivision candidates; variable occurrences contribute none. (`mini_temp_occs` in [`SubdivApi.v`](./rocq/SubdivApi.v))
>
> **Operations:** `35` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). In the verified fork, of these operations: `25` class A1, `4` class B, `4` class C; `2` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `1` of the operations that analyses call received the same arguments in every counted call. Analyses also call `2` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The differential script passed on `2026-12-18` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Isolated formal verification prototype of Frama-C `34.0~beta`'s Eva `Subdivided_evaluation` subsystem (`src/plugins/eva/engine/subdivided_evaluation.{ml,mli}`): abstract value splitting for integer intervals, IEEE-754 float intervals (`-0.0`, `+0.0`, `+/-inf`, `NaN`), and multi-base pointers; budgeted two-pass subdivided expression evaluation (`evaluate ~subdivnb`) with alarm union across all disjuncts (including bottom disjuncts); and finite-enumeration guard reduction (`reduce_by_enumeration`) (**34 exported operations**).

The theory `SubdividedEvalVerified` is proved in **Rocq 9.2.0** with **zero `Admitted`** and **zero custom axioms**, composed directly and read-only on the six sibling theories [`Ival_core`](../ival-verified/README.md), [`Fval_core`](../fval-verified/README.md), [`Offsetmap_core`](../offsetmap-verified/README.md), [`Cvalue_core`](../cvalue-verified/README.md), [`Model_core`](../model-verified/README.md), and [`Engine_core`](../engine-verified/README.md) (no proof duplication, no edits to sibling `.v` files), and proved sound against upstream **CompCert `3.18`** `compcert.cfrontend.{Ctypes,Cop,Clight}` with zero manual CompCert mirrors. It is extracted to native **OCaml 5.5.2** with the three audited shims of [`../fval-verified/rocq/`](../fval-verified/README.md) (byte-identical copies), and validated offline against live **Frama-C 34.0~beta** Eva and a 4-way C99 `gcc`/`clang` ground-truth oracle, with zero modifications to Frama-C itself.

---

## File Index

- **Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 Verification Image:** [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) (`subdivided-eval-rocq:local`; byte-identical `ARG`/`FROM`/`RUN`/`ENV` layers before `LABEL` to [`../engine-verified/docker/Dockerfile.rocq`](../engine-verified/docker/Dockerfile.rocq) for Docker layer-cache sharing)
- **Rocq Formalization & Proofs (`4,454` LoC, `145` proved statements = `78` Theorems + `67` Lemmas, recorded in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) by [`./rocq/verify.sh`](./rocq/verify.sh)):**
  - [`./rocq/dune`](./rocq/dune), [`./rocq/dune-project`](./rocq/dune-project): theory `SubdividedEvalVerified` depending on `Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified EngineVerified`
  - [`./rocq/SubdivSplit.v`](./rocq/SubdivSplit.v): `split_int_set`, congruence-preserving `split_itv`, `split_fval` (`NaN`, `-inf`, `+inf`, `-0.0`/`+0.0` separation, finite midpoints), `split_ival`, `split_cval` (multi-base pointers), `split_env_list`, `enumerate_ival`, `enumerate_cval`, with well-formedness, cover preservation, and strict decrease / boundedness proofs (`1,133` LoC, `20` Theorems, `21` Lemmas)
  - [`./rocq/SubdivEval.v`](./rocq/SubdivEval.v): `select_nonlinear_vars` and `select_influential_vars` (rejecting volatile lvalues and non-singleton locations), budgeted two-pass `subdiv_evaluate`, `flatten_disjuncts` (unions `Alarmset` across all disjuncts including bottom disjuncts, joins non-bottom hypotheses), `cv_contains_zero` / `cv_contains_non_zero`, and `reduce_by_enumeration` with soundness proofs (`1,138` LoC, `20` Theorems, `24` Lemmas)
  - [`./rocq/SubdivApi.v`](./rocq/SubdivApi.v): 34-operation non-dependent `SUBDIVIDED_EVAL_CORE` extraction API (`api_exported_ops := 34`), including `api_subdiv_eval_mini` and `api_reduce_enum_mini` instantiated on `EvalExprs.engine_eval_ops` (`367` LoC, `4` Theorems, `1` Lemma)
  - [`./rocq/SubdivCompCertBridge.v`](./rocq/SubdivCompCertBridge.v): end-to-end soundness of subdivided evaluation and `reduce_by_enumeration` against upstream CompCert `3.18` `Clight.eval_expr` and `Cop` across integer arithmetic/wraparound/div/shift, IEEE-754 binary64/binary32 floats (`-0.0`/`+0.0`/`+/-inf`/`NaN`, `x - x`, `x * (1.0 - x)`), multi-base pointer differences, memory load progress, and UB-implies-alarm contrapositives (`1,240` LoC, `24` Theorems, `21` Lemmas)
  - [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v): closed negative witnesses (`10` Theorems, all `Closed under the global context`, `234` LoC), including `WITNESS bug_subdiv_volatile_lvalue_unsound diff=bug_subdiv_volatile_lvalue_unsound` (`SUBDIV-01`, GitHub Issue #42) plus structural hazards (dropping alarms from bottom disjuncts, imprecise pointer `*p - *p`, float split dropping `-0.0`/`NaN`, and `bounds_int` unbounded non-zero-residue congruence)
  - [`./rocq/Extract.v`](./rocq/Extract.v): `Print Assumptions` on every top-level `Theorem` (`78`/`78`) and OCaml extraction directives (`342` LoC)
- **Audited Shims, Extracted OCaml & Verification Driver:**
  - [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC), [`./rocq/float_shim.ml`](./rocq/float_shim.ml) (`361` LoC), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (`125` LoC): byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml), [`../fval-verified/rocq/float_shim.ml`](../fval-verified/rocq/float_shim.ml), and [`../fval-verified/rocq/float_shim_stubs.c`](../fval-verified/rocq/float_shim_stubs.c)
  - [`./rocq/extracted/subdivided_eval_rocq.ml`](./rocq/extracted/subdivided_eval_rocq.ml) (`10,646` LoC), [`./rocq/extracted/subdivided_eval_rocq.mli`](./rocq/extracted/subdivided_eval_rocq.mli) (`2,490` LoC)
  - [`./rocq/verify.sh`](./rocq/verify.sh) (6 gates), [`./rocq/rocq_report.json`](./rocq/rocq_report.json)
- **Differential Harness & C99 Oracle:**
  - [`./diff/c99_subdiv_oracle.c`](./diff/c99_subdiv_oracle.c) (`1,098` LoC, `40` programs), [`./diff/diff_probe.ml`](./diff/diff_probe.ml) (`1,249` LoC), [`./diff/run_diff.sh`](./diff/run_diff.sh) (`160` LoC), [`./diff/diff_report.json`](./diff/diff_report.json)
- **Trusted Computing Base Audit:** [`./TCB_AUDIT.md`](./TCB_AUDIT.md)
- **Host & Docker Test Suite:** [`./tests/test_subdivided_eval_verified.py`](./tests/test_subdivided_eval_verified.py)
- **Architecture & Verification Plan:** [`../docs/PLAN_SUBDIVIDED_EVAL_VERIFIED.md`](../docs/PLAN_SUBDIVIDED_EVAL_VERIFIED.md)
- **Reference Frama-C Container:** `framac-analysis:latest` (override via `FRAMAC_IMAGE`; Frama-C `34.0~beta`, OCaml `5.5.2`)

---

## Scope (34 Exported `SUBDIVIDED_EVAL_CORE` Operations)

The extracted [`./rocq/extracted/subdivided_eval_rocq.ml`](./rocq/extracted/subdivided_eval_rocq.ml) exposes 34 `api_*` operations (counted by `api_exported_ops := 34` in [`./rocq/SubdivApi.v`](./rocq/SubdivApi.v); zero `Obj.magic`, zero `assert false`, zero physical equality `==`, zero mutable references):

- **Splitting & enumeration (10):** `api_split_int_set`, `api_split_itv`, `api_split_fval32`, `api_split_fval64`, `api_split_ival`, `api_split_cval`, `api_can_subdivide_cval`, `api_split_env_list`, `api_enumerate_ival`, `api_enumerate_cval`
- **Selection, subdivision & enumeration reduction (10):** `api_select_nonlinear_vars`, `api_select_influential_vars`, `api_is_enumerable_cval`, `api_scale_budget`, `api_subdiv_evaluate`, `api_flatten_disjuncts`, `api_cv_contains_zero`, `api_cv_contains_non_zero`, `api_cond_may_hold_cval`, `api_reduce_by_enumeration`
- **Clight / `mini_expr` evaluation & reduction (3):** `api_mini_temp_occs`, `api_subdiv_eval_mini`, `api_reduce_enum_mini`
- **Constructors & observers (11):** `api_cv_range`, `api_cv_f64_range`, `api_cv_f32_range`, `api_cv_is_bottom`, `api_cv_int_min`, `api_cv_int_max`, `api_disjunct_val`, `api_disjunct_alarms`, `api_disjunct_hyps`, `api_make_state`, `api_empty_actx`

---

## Summary of Verified Results

Proof metrics come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (written by [`./rocq/verify.sh`](./rocq/verify.sh) inside `subdivided-eval-rocq:local`) and differential metrics come from [`./diff/diff_report.json`](./diff/diff_report.json) (produced offline with `--network=none` inside `framac-analysis:latest`, `seed=42`, `elapsed_seconds=2.732`):

| Verification Layer | Result | Key Metric |
| :--- | :--- | :--- |
| **Rocq 9.2.0 Proof Suite** | PASS | `145` proved statements (`78` Theorems + `67` Lemmas) across `4,454` Rocq LoC in `6` `.v` files; isolated 7-theory offline dune build (`61.128s`); **`0` `Admitted`**, **`0` custom axioms** |
| **`Print Assumptions` Audit** | PASS | `78`/`78` theorems audited: `33` `Closed under the global context` (including all `10` in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v)), `45` `Stdlib.Reals`-only, `0` CompCert `Events` parameters, `0` unexpected axioms |
| **Upstream CompCert `3.18` Clight Bridge** | PASS | `24` Theorems + `21` Lemmas in [`./rocq/SubdivCompCertBridge.v`](./rocq/SubdivCompCertBridge.v) directly importing `compcert.cfrontend.{Ctypes,Cop,Clight}`; `0` manual mirrors |
| **Extraction & Native OCaml 5.5.2 Build** | PASS | `extracted/subdivided_eval_rocq.ml` (`10,646` LoC) + `.mli` (`2,490` LoC); `34` exported ops; **`0` `Obj.magic`**, **`0` `assert false`**, **`0` `==`**, **`0` mutable refs**; byte-identical to fresh extraction |
| **Part A: Extracted `SubdividedEval_core` API** | PASS | `11,751` API cases (int/f32/f64 split cover, enumeration, volatile/imprecise rejection, `reduce_by_enumeration`, `api_subdiv_evaluate`): **`0` soundness failures**, `0` crashes |
| **Part B: C99 `gcc`/`clang` Oracle Programs** | PASS | `40` programs, `4,066` concrete records bit-for-bit identical across `gcc`/`clang` (`-O2`/`-O0`) + ASan/UBSan; `37,002` Frama-C checks across `-eva-subdivide-non-linear {0, 2, 4, 16, 64, 256}`: **`0` soundness failures**, `0` crashes; monotonic tightening (`33 -> 35 -> 36 -> 38` tighter variables, alarms `6 -> 4`) |
| **Part C: Seeded Generated Snippets** | PASS | `120` snippets, `1,767` concrete runs (`ubsan+asan+msan` clean); `10,602` Frama-C checks: **`0` soundness failures**, `0` crashes |
| **Part D: Live Defect Reproducer (`SUBDIV-01`)** | PASS | `bug_subdiv_volatile_lvalue_unsound` (Issue #42) reproduced live on Frama-C `34.0~beta` (`subdiv=0` control vs `subdiv=256` false Valid proof and dropped alarms) |

---

## Frama-C 34.0~beta Findings

[`./diff/diff_report.json`](./diff/diff_report.json) catalogs `1` confirmed `known_bug`, `1` `design_assumption`, `1` `documented_precondition`, and `1` `rejected_candidate`. Per Section 1 of [`../AGENTS.md`](../AGENTS.md), no ad-hoc upstream bug report file is created in this repository; the confirmed defect is tracked on GitHub (`Harvester57/Frama-C-verification` Issue #42).

### Confirmed Soundness Defect (1)

1. **`bug_subdiv_volatile_lvalue_unsound` (`SUBDIV-01`, GitHub Issue #42, category `soundness`, Part D):**
   - **Upstream location:** `plugins/eva/src/engine/subdivided_evaluation.ml:704-707` (`Subdivided_evaluation.Make.make_info_list`).
   - **Root cause:** `make_info_list` filters candidate non-linear lvalues only by `can_be_subdivided (get_cval info.lv_value)` and never checks `info.lv_record.volatile_expr` or `Loc.is_volatile`, unlike `reduce_by_enumeration` (`subdivided_evaluation.ml:835`) and `evaluation.ml:1715`. During `subdivide_lvals`, `update_variables` caches each split subinterval in `cleared_valuation`, forcing every occurrence of a `volatile` lvalue inside `expr` to read the same subinterval, violating C99 volatile semantics (6.7.3p6, 5.1.2.3).
   - **Live witness on Frama-C `34.0~beta`:**
     - `volatile unsigned char v; int r = v - v; //@ assert r == 0;` with `-eva-subdivide-non-linear 0` gives `unknown` and `r in [-255..255]`, whereas `-eva-subdivide-non-linear 256` proves `r == 0` **Valid** (`r in {0}`).
     - On `volatile int v; int r1 = v - v;` and `volatile double dv; double d1 = dv - dv;`, `-eva-subdivide-non-linear 16` / `256` narrows the ranges and drops `signed_overflow` and `\is_finite(\sub_double(dv, dv))` alarms.
   - **Verified behavior (`SubdividedEval_core`):** `select_nonlinear_vars` rejects any lvalue with `lo_volatile = true`, preserving the full range and all alarms; proved in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (`refute_buggy_subdiv_volatile_lvalue_unsound` and `fixed_subdiv_volatile_lvalue_unsound_satisfies_spec`).

### Design Assumptions, Preconditions, and Rejected Candidates (Not Defects)

- **`design_subdiv_budget_scaling` (`subdivided_evaluation.ml:748-752`):** for `3 < nb < 63` simultaneous lvalues, Eva scales `subdivnb` to `(subdivnb * nb) / (1 lsl (nb - 1))`; soundness holds for every finite budget.
- **`precond_subdiv_non_negative_budget` (`subdivided_evaluation.ml:780-783`):** `subdivnb <= 0` disables subdivision cleanly; `SubdividedEval_core` uses a `nat` fuel parameter.
- **`cand_subdiv_nonvolatile_unsound`:** non-volatile integer, IEEE-754 float (`-0.0`/`+0.0`/`+/-inf`/`NaN`/subnormals), multi-base pointer, and aliased expressions showed `0` soundness failures and `0` crashes across `37,002` Part B checks and `10,602` Part C checks.

---

## Reproducible Commands (Windows PowerShell)

All offline Docker runs use `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (never `-v` bind mounts under Docker VMM on OneDrive).

### 1. Build the Verification Image (One-Time)

```powershell
docker build -f subdivided-eval-verified/docker/Dockerfile.rocq -t subdivided-eval-rocq:local subdivided-eval-verified/docker
```

### 2. Replay the Proofs Offline (Multi-Theory Staging)

```powershell
$stage = Join-Path $env:TEMP "subdivided-eval-stage-replay"
Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
New-Item -ItemType Directory $stage | Out-Null
Copy-Item -Recurse subdivided-eval-verified "$stage/subdivided-eval-verified"
foreach ($d in "ival", "fval", "offsetmap", "cvalue", "model", "engine") {
  New-Item -ItemType Directory -Force "$stage/$d-verified" | Out-Null
  Copy-Item -Recurse "$d-verified/rocq" "$stage/$d-verified/rocq"
}
$cid = docker create --network=none --entrypoint bash subdivided-eval-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/subdivided-eval-verified/rocq && bash verify.sh"
try {
  docker cp "$stage/." "${cid}:/tmp/src"
  docker start -a $cid
} finally {
  docker rm -f $cid | Out-Null
}
```

### 3. Host Unit Tests, Linters & Offline Docker Integration Tests

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest subdivided-eval-verified/tests
python -m ruff check subdivided-eval-verified/tests
python -m mypy subdivided-eval-verified/tests

# Replays rocq/verify.sh in subdivided-eval-rocq:local and diff/run_diff.sh in framac-analysis:latest:
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest subdivided-eval-verified/tests
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for the axiom partition, shim and extraction audit, and differential oracle audit.
