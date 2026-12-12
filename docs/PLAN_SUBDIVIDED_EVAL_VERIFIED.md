# Architecture & Verification Plan: Formally Verified `SubdividedEval_core` (`subdivided-eval-verified/`)

> **Status: COMPLETED (Worktree `feat/subdivided-eval-verified`, shipped in [`../subdivided-eval-verified/README.md`](../subdivided-eval-verified/README.md))**
>
> Every phase below has been implemented, formally proved (6/6 gates in [`../subdivided-eval-verified/rocq/rocq_report.json`](../subdivided-eval-verified/rocq/rocq_report.json)), audited in [`../subdivided-eval-verified/TCB_AUDIT.md`](../subdivided-eval-verified/TCB_AUDIT.md), and validated offline against live Frama-C `34.0~beta` Eva and a four-way `gcc`/`clang` C99 oracle ([`../subdivided-eval-verified/diff/diff_report.json`](../subdivided-eval-verified/diff/diff_report.json)).

---

## 0. Goal

`SubdividedEval_core` verifies Frama-C `34.0~beta` Eva's non-linear expression subdivision and finite-enumeration guard reduction (`src/plugins/eva/engine/subdivided_evaluation.{ml,mli}`, integrated into `evaluation.ml`):

1. **Abstract value splitting (`SubdivSplit.v`).** Partitioning integer intervals (`Ival`), IEEE-754 float intervals (`Fval`, including `-0.0`, `+0.0`, `+inf`, `-inf`, and `NaN`), and multi-base pointer/scalar `Cvalue` abstract values into bounded disjuncts with proved cover preservation and termination.
2. **Subdivided evaluation and enumeration reduction (`SubdivEval.v`).** Recursive `evaluate ~subdivnb` (non-linear lvalue selection, budget scaling, sub-valuation splitting, result/sub-valuation joining, and `Alarmset` union across all disjuncts including bottom disjuncts) and `reduce_by_enumeration` (enumerating finite values of correlated variables under a boolean guard).
3. **Upstream CompCert `3.18` soundness bridge (`SubdivCompCertBridge.v`).** Direct proof against upstream `compcert.cfrontend.{Ctypes,Cop,Clight}` with zero manual CompCert mirrors, covering integer wraparound/overflow/div/shift, IEEE-754 floating-point non-linear expressions (`x * (1.0 - x)`, `x - x`, specials), multi-base pointer differences, and undefined-behavior alarms.
4. **Clean extraction and differential validation.** Zero-axiom-core OCaml extraction (`SubdividedEval_core`) composed read-only on `IvalVerified` ([`../ival-verified/README.md`](../ival-verified/README.md)), `FvalVerified` ([`../fval-verified/README.md`](../fval-verified/README.md)), `OffsetmapVerified` ([`../offsetmap-verified/README.md`](../offsetmap-verified/README.md)), `CvalueVerified` ([`../cvalue-verified/README.md`](../cvalue-verified/README.md)), `ModelVerified` ([`../model-verified/README.md`](../model-verified/README.md)), and `EngineVerified` ([`../engine-verified/README.md`](../engine-verified/README.md)) on the unified Track B stack of [`../AGENTS.md`](../AGENTS.md), validated offline against live Frama-C `34.0~beta` Eva and a four-way `gcc`/`clang` C99 oracle.

---

## 1. Architecture (`subdivided-eval-verified/`)

### 1.1 Upstream Frama-C `34.0~beta` Algorithm Summary

Extracted from `framac-analysis:latest` (`subdivided_evaluation.ml`, 930 LoC; `subdivided_evaluation.mli`, 38 LoC; `evaluation.ml`, 1,773 LoC):

- **`evaluate ~subdivnb` (`subdivided_evaluation.ml` L780-783 -> `subdivide_evaluation` L718-778):**
  1. Evaluates the expression without subdivision (`Eva.evaluate ~subdivided:false`). If the result is `Bottom` or fails `can_be_subdivided` (`Cvalue.V.is_arithmetic && not cardinal_zero_or_one`), returns the default result.
  2. Selects non-linear lvalues and minimal enclosing subexpressions via `gather_non_linear` (L76-103), `union` (L51-68), and `reverse_map` (L136-142), merging co-dependent lvalues and ordering subexpressions by decreasing depth.
  3. Re-evaluates each selected lvalue in `initial_valuation` (`make_info_list`, L704-707) and scales the budget for `nb` simultaneous lvalues (`3 < nb && nb < 63 -> (subdivnb * nb) / (1 lsl (nb - 1))`, L748-752).
  4. Runs `subdivide_lvals` (L632-687): clears enclosing expressions above the chosen lvalues, maintains a leftist min-heap (`Subdivision`, L427-477) of disjuncts, and runs `do_subdiv` (L574-607) twice (optimizing `better_min_bound` then `better_max_bound`) with early stop against sure bounds from endpoint singletons.
  5. Flattens disjuncts (`flatten`, L495-513): joins non-bottom results and sub-results, unions all alarms (including alarms from bottom disjuncts), and joins hypotheses only from non-bottom disjuncts to reduce lvalue valuations.
  6. Chains across remaining subexpressions in `tail` (L762-776) by clearing enclosing expressions above each subdivided subexpression and re-evaluating.
- **`reduce_by_enumeration` (`subdivided_evaluation.ml` L793-929; called from `evaluation.ml` L1715-1717):**
  1. Triggered when `activated && Parameters.EnumerateCond.get ()`, the condition is non-volatile, and backward reduction raises `Not_Exact_Reduction`.
  2. `get_influential_vars` (L831-858) collects non-volatile singleton-location lvalues whose `Cvalue.V` satisfies `is_enumerable` (not singleton, not imprecise/garbled, fewer than 5 bases).
  3. `reduce_by_cond_enumerate` (L874-920) enumerates the first influential expression via `fold_enumerate` (exact `Cvalue.V.fold_enum` when cardinal `< succ (Int_set.get_small_cardinal ())`, else `Cvalue.V.fold_i` + `Ival.fold_int_bounds`), retaining and joining all subvalues for which `condition_may_still_be_true` holds.

### 1.2 Design Decisions

1. **Stack and Docker layer-cache sharing.** [`../subdivided-eval-verified/docker/Dockerfile.rocq`](../subdivided-eval-verified/docker/Dockerfile.rocq) uses identical Track B `RUN` layers before `LABEL` as [`../engine-verified/docker/Dockerfile.rocq`](../engine-verified/docker/Dockerfile.rocq) and [`../cvalue-verified/docker/Dockerfile.rocq`](../cvalue-verified/docker/Dockerfile.rocq) (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`, image tag `subdivided-eval-rocq:local`).
2. **Read-only sibling composition.** [`../subdivided-eval-verified/rocq/dune`](../subdivided-eval-verified/rocq/dune) declares theory `SubdividedEvalVerified` depending on `(theories Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified EngineVerified)`. Sibling `*-verified/rocq` theories are copied read-only (without `Extract.v`) into an isolated temporary build directory during verification.
3. **Byte-identical extraction shims.** [`../subdivided-eval-verified/rocq/zarith_shim.ml`](../subdivided-eval-verified/rocq/zarith_shim.ml), [`../subdivided-eval-verified/rocq/float_shim.ml`](../subdivided-eval-verified/rocq/float_shim.ml), and [`../subdivided-eval-verified/rocq/float_shim_stubs.c`](../subdivided-eval-verified/rocq/float_shim_stubs.c) are byte-identical copies of [`../fval-verified/rocq/`](../fval-verified/rocq/).
4. **Cover preservation for all splits.** Every splitting primitive (`split_ival`, `split_fval`, `split_cval`, and multi-variable product splits) proves `gamma v <= Union_{v' in split v} gamma v'`, ensuring no concrete integer, IEEE-754 special (`-0.0`, `+0.0`, `+/-inf`, `NaN`), or pointer offset is lost.
5. **Sound alarm preservation on bottom disjuncts.** Disjunct joining must union `Alarmset` across every disjunct, including disjuncts whose value evaluation yields `Bottom`, so UB alarms raised on infeasible-looking branches are never dropped.
6. **Volatile and aliased lvalues.** Subdivided evaluation must exclude volatile lvalues (where two reads of `v` in `v - v` may return distinct values) and must not unsoundly correlate reads through imprecise pointers (`*p - *p`).
7. **Strict workspace isolation.** All new files live strictly under [`../subdivided-eval-verified/`](../subdivided-eval-verified/) and this plan; no existing `*-verified/` directory, root `README.md`, or root `pyproject.toml` is modified on this branch.

### 1.3 Axiom Footprint

As in [`../engine-verified/rocq/verify.sh`](../engine-verified/rocq/verify.sh), [`../subdivided-eval-verified/rocq/verify.sh`](../subdivided-eval-verified/rocq/verify.sh) audits `Print Assumptions` for every `Theorem` in `Extract.v` across three classes:

- **`Closed under the global context`:** all discrete splitting, lattice, alarmset, and `NegativeWitnesses.v` theorems.
- **`Stdlib.Reals`-only:** theorems over Flocq / CompCert floats or `Clight.eval_expr` / `Mem.load` (at most the 4 standard `Stdlib.Reals` axioms).
- **`Stdlib.Reals` + upstream CompCert `Events` parameters:** only if a theorem explicitly mentions `ClightBigstep.exec_stmt`.

Zero custom axioms, zero `Admitted`, zero `Parameter` declarations in `SubdividedEvalVerified`.

### 1.4 Modular Proof Stack

1. `subdivided-eval-verified/rocq/SubdivSplit.v`: `split_ival`, `split_fval` (`-0.0`/`+0.0`/`+/-inf`/`NaN`), `split_cval` (multi-base pointers), multi-variable splitting, cover preservation, and boundedness/termination theorems.
2. `subdivided-eval-verified/rocq/SubdivEval.v`: recursive `evaluate ~subdivnb`, lvalue selection, budget handling, disjunct value/sub-valuation/alarm joining, `reduce_by_enumeration`, and core soundness theorems.
3. `subdivided-eval-verified/rocq/SubdivCompCertBridge.v`: end-to-end soundness of subdivided evaluation and enumeration reduction against upstream CompCert `3.18` `Clight.eval_expr` and `Cop` semantics (integers, IEEE-754 floats, pointer differences, and alarms).
4. `subdivided-eval-verified/rocq/SubdivApi.v`: non-dependent extractable `SUBDIVIDED_EVAL_CORE` API.
5. `subdivided-eval-verified/rocq/NegativeWitnesses.v`: closed (`Closed under the global context`) refutation and fixed-implementation theorems for soundness hazards and any live Frama-C defects confirmed during bug hunting.
6. `subdivided-eval-verified/rocq/Extract.v`: OCaml extraction to `rocq/extracted/subdivided_eval_rocq.{ml,mli}` plus `Print Assumptions` for every theorem.
7. [`../subdivided-eval-verified/rocq/verify.sh`](../subdivided-eval-verified/rocq/verify.sh): 6-gate offline verification script.

---

## 2. Differential Validation & Upstream Risk Areas

### 2.1 Five-Part Differential Suite (`subdivided-eval-verified/diff/`)

1. **Four-way C99 non-linear oracle (`c99_subdiv_oracle.c`):** compiled and run with `gcc -O0`, `gcc -O2`, `clang -O0`, `clang -O2` plus ASan+UBSan, exercising integer non-linear expressions (overflow, div/mod, shifts), IEEE-754 floats (`x * (1.0 - x)`, `x - x`, `-0.0`, `+0.0`, `+/-inf`, `NaN`, subnormals), multi-base pointer differences, volatile/aliased lvalues (`*p - *p`, `v - v`), and `reduce_by_enumeration` guards.
2. **Live Frama-C `34.0~beta` sweep (`diff_probe.ml`, `run_diff.sh`):** executed offline in `framac-analysis:latest` comparing `-eva-subdivide-non-linear 0` vs `N` (`2, 4, 16, 64, 256`) and `-eva-enumerate-cond`.
3. **Extracted `SubdividedEval_core` parity:** checks that every concrete C99 oracle result is contained in both Frama-C Eva and extracted `subdivided_eval_rocq.ml`, and measures precision improvements from subdivision.
4. **Live defect and negative-witness reproducers:** standalone reproducers for any live Frama-C defects confirmed by `bughunter`, cross-checked against `NegativeWitnesses.v`.
5. **Machine-readable report (`diff_report.json`):** consumed by `verify.sh` gate 6 and `tests/test_subdivided_eval_verified.py`.

### 2.2 Suspicious Upstream Paths Under Investigation

Initial source inspection of `subdivided_evaluation.ml` identified six priority paths to probe live against Frama-C `34.0~beta`:

1. **Volatile lvalues in `evaluate`:** `gather_non_linear` / `get_info` / `make_info_list` do not check `Loc.is_volatile` or `volatile_expr` (unlike `reduce_by_enumeration` L835 and `evaluation.ml` L1715); e.g., `volatile unsigned char v; int r = v - v;` under `-eva-subdivide-non-linear 256`.
2. **Global mutable `Subdivision.cmp_result` (L431, L575-606):** saved and restored without `Fun.protect`; check exception safety and re-entrancy via domain oracle calls (`evaluation.ml` L1197).
3. **Multi-subexpression chaining alarm handling (L762-776):** drops alarms directly returned by `subdivide ~expr:subexpr` and relies on `update_expr` / cache hits.
4. **`bounds_int` congruence injection (L201):** injects `Z.zero` for unbounded congruence `Top(None, None, r, m)` even when `r <> 0` (potential premature early-stop precision defect in `compute_sure_bounds`).
5. **`fold_enumerate` fallback and `condition_may_still_be_true` (L814-826, L885-889):** behavior on large intervals (`Ival.fold_int_bounds`), floats (`NaN`, `-0.0`), and multi-base pointers when `UndefinedPointerComparisonPropagateAll` is false.
6. **Budget scaling boundary (L749):** `3 < nb && nb < 63` skips scaling for `nb >= 63`, and `bounds_cvalue`/`subdivide` use `assert false` on unexpected `Cvalue` shapes.

Any confirmed Frama-C defect will be immediately tracked as a GitHub issue on `Harvester57/Frama-C-verification` per Section 1 of [`../AGENTS.md`](../AGENTS.md), with zero ad-hoc upstream report files inside this repository.

---

## 3. Phased Execution (Swarm Topology) & Verification Gates

| Worker | Owned Files / Scope |
| :--- | :--- |
| `scout` | Upstream Frama-C `34.0~beta` source extraction (`subdivided_evaluation.{ml,mli}`, `evaluation.{ml,mli}`), repo convention and GitHub issue audit |
| `scaffolder` | Worktree `feat/subdivided-eval-verified`, `docker/Dockerfile.rocq` (`subdivided-eval-rocq:local`), byte-identical shims, directory skeleton, draft `rocq/verify.sh`, this plan |
| `bughunter` | Live offline bug hunting against `framac-analysis:latest` across int/float/pointer/volatile/enumeration matrices; GitHub issue filing for confirmed defects |
| `prover-core` | `rocq/SubdivSplit.v`, `rocq/SubdivEval.v`, `rocq/SubdivApi.v`, `rocq/NegativeWitnesses.v`, `rocq/Extract.v`, `rocq/extracted/subdivided_eval_rocq.{ml,mli}`, finalized `rocq/verify.sh` |
| `prover-bridge` | `rocq/SubdivCompCertBridge.v` (direct upstream `coq-compcert.3.18` `Clight.eval_expr` / `Cop` bridge) |
| `diff-eng` | `diff/c99_subdiv_oracle.c`, `diff/diff_probe.ml`, `diff/run_diff.sh`, `diff/diff_report.json`, `ocaml/`, `tests/test_subdivided_eval_verified.py` |

### Mandatory Verification Gates

- **Offline Docker protocol ([`../AGENTS.md`](../AGENTS.md) Sec 2):** all container runs use `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` with writable container paths (`/tmp/work`); never `-v` host bind mounts on OneDrive.
- **6-gate `rocq/verify.sh`:** (1) source hygiene (ASCII, LF, no tabs, no `Admitted`/axioms/solver caches), (2) clean offline multi-theory `dune build`, (3) strict 3-class `Print Assumptions` audit covering every `Theorem`, (4) extraction hygiene (`0 Obj.magic`, `0 assert false`, `0 ==`, `0 mutable refs`, byte-identical to `rocq/extracted/`), (5) OCaml compilation + `SUBDIVIDED_EVAL_CORE` interface & smoke checks, (6) `NegativeWitnesses.v` cross-check against `diff/diff_report.json` and generation of `rocq/rocq_report.json`.
- **Host test & lint gates:** `pytest`, `ruff`, and `mypy` clean on `subdivided-eval-verified/tests/test_subdivided_eval_verified.py` (unit hygiene/parity/report tests plus Docker integration tests gated on `FRAMAC_DOCKER_TESTS=1`).

---

## 4. Deviations and Results

- **Rocq 9.2.0 proof totals ([`../subdivided-eval-verified/rocq/rocq_report.json`](../subdivided-eval-verified/rocq/rocq_report.json)):** `6/6` gates passed (`61.128s` clean offline dune build), `145` proved statements (`78` Theorems + `67` Lemmas, `4,454` Rocq LoC across `6` `.v` files), `0` `Admitted`, `0` custom axioms (`33` `Closed under the global context`, `45` `Stdlib.Reals`-only, `0` CompCert `Events` parameters).
- **Extraction & OCaml:** `34` exported ops (`api_exported_ops = 34`) in [`../subdivided-eval-verified/rocq/extracted/subdivided_eval_rocq.ml`](../subdivided-eval-verified/rocq/extracted/subdivided_eval_rocq.ml) (`10,646` LoC) + `.mli` (`2,490` LoC); `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs.
- **Differential validation ([`../subdivided-eval-verified/diff/diff_report.json`](../subdivided-eval-verified/diff/diff_report.json), `seed=42`, `2.732s`):** Part A `11,751` API cases (`0` failures), Part B `40` oracle programs / `4,066` concrete records / `37,002` Frama-C checks across `-eva-subdivide-non-linear {0, 2, 4, 16, 64, 256}` (`0` failures, monotonic tightening `33 -> 35 -> 36 -> 38`, alarms `6 -> 4`), Part C `120` seeded snippets / `1,767` runs / `10,602` checks (`0` failures), Part D live reproducer for `SUBDIV-01`.
- **Confirmed live Frama-C `34.0~beta` defect (1):** `bug_subdiv_volatile_lvalue_unsound` (`SUBDIV-01`, GitHub Issue #42, `plugins/eva/src/engine/subdivided_evaluation.ml:704-707`), refuted and proved fixed in [`../subdivided-eval-verified/rocq/NegativeWitnesses.v`](../subdivided-eval-verified/rocq/NegativeWitnesses.v).
- **Deviation from initial draft:** extracted OCaml artifact is named `rocq/extracted/subdivided_eval_rocq.{ml,mli}` (matching `SubdivApi.v`); all bridge theorems are stated at the `Clight.eval_expr` / `Cop` level, so `0` theorems require CompCert `Events` parameters.
