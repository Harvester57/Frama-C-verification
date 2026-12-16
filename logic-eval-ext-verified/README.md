# LogicEvalExt_core: Verified Extended ACSL Evaluation for Frama-C Eva

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A collection of separate operations that return a three-valued status: classification of an abstract double, arithmetic and comparison on real intervals with optional rational bounds, lifetime predicates on a state giving each base a kind and an abstract lifetime, initialization predicates on lists of byte flags, and behavior and specification status combinators. Terms under labels are a syntax with integer constants, cell reads, addition and the at-label construct.
>
> **Central types:** `status` (inductive type, `3` constructors, [`ExtCommon.v`](./rocq/ExtCommon.v)); `term` (inductive type, `4` constructors, [`Labels.v`](./rocq/Labels.v)); `ritv` (inductive type, `2` constructors, [`FloatReal.v`](./rocq/FloatReal.v)); `astate` (record, `3` fields, [`Lifetime.v`](./rocq/Lifetime.v)).
>
> **Limits of the model:**
>
> - No syntax type for ACSL predicates is defined; each predicate is its own operation from abstract arguments to a status. (`api_is_finite` in [`LogicEvalExtApi.v`](./rocq/LogicEvalExtApi.v))
> - The term syntax under labels has integer constants, cell reads, addition and the at-label construct only. (`term` in [`Labels.v`](./rocq/Labels.v))
> - Reals are rationals, and the floating-point operations of the interface are on double precision only. ([`LogicEvalExtApi.v`](./rocq/LogicEvalExtApi.v))
> - Behaviors, assigns and from clauses have no syntax type; the corresponding operations take statuses and integer lists. (`api_active_behaviors` in [`LogicEvalExtApi.v`](./rocq/LogicEvalExtApi.v))
>
> **Operations:** `52` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `7` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `2` class A1, `5` class B, `45` class C (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*).
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-14`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

This stage verifies the parts of the Frama-C `34.0~beta` Eva logic evaluation that [`../logic-eval-verified/`](../logic-eval-verified/README.md) does not cover: floating-point and real ACSL terms, memory-lifetime and indeterminate-memory predicates, multi-label `\at`, loop annotations, behaviors, specification transfer and the library fallback. It also reports the live defects that the hunt confirmed in these parts of the analyzer.

| Item | Value |
| :--- | :--- |
| Upstream files | `legacy/eval_terms.ml`, `legacy/eval_op.ml`, `legacy/eval_annots.ml`, `legacy/logic_inout.ml`, `engine/transfer_logic.ml`, `engine/transfer_specification.ml`, `utils/active_behaviors.ml`, `utils/library_functions.ml` |
| Stack | Track B: Rocq `9.2.0`, Flocq `4.2.2`, CompCert `3.18`, OCaml `5.5.2`, Zarith `1.14` |
| Composition | read-only on `IvalVerified` and `FvalVerified` |
| Proofs | 10 files, 2909 lines, 84 theorems and 50 lemmas, 0 `Admitted`, 0 custom axioms |
| Axiom audit | 81 theorems closed under the global context, 3 with the `Stdlib.Reals` axioms and the CompCert `Events` parameters, all 3 in the bridge |
| Extraction | 59 `api_*` operations in `extracted/logic_eval_ext_core_rocq.{ml,mli}`, with the Zarith and float shims of `fval-verified` (byte-identical) |
| Differential suite | C99 oracle (4 compilers, ASan/UBSan), 7 of 7 reproducers with controls, 60 snippets and 690 checks with 0 unsound, 3200 comparisons with the installed `Fval` and `Ival`, 23930 replay checks of the extraction |
| Live defects | 7, issues [123](https://github.com/Harvester57/Frama-C-verification/issues/123) to [129](https://github.com/Harvester57/Frama-C-verification/issues/129) |

---

## Layout

| Path | Content |
| :--- | :--- |
| [`./rocq/ExtCommon.v`](./rocq/ExtCommon.v) | Statuses, three-valued connectives, status of an implication, kernel consolidation of statuses with hypotheses |
| [`./rocq/FloatReal.v`](./rocq/FloatReal.v) | `\is_finite`, `\is_infinite`, `\is_NaN`, `\is_plus_infinity`, `\is_minus_infinity` and their reductions on `FvalVerified` intervals; ACSL reals as rationals (arithmetic, `\abs`, `\min`, `\max`, relations); the real value of a float and the signed zeros; `\max` / `\min` over an integer range |
| [`./rocq/Lifetime.v`](./rocq/Lifetime.v) | `\freeable`, `\allocable`, `\fresh` from the lifetime of bases; `\initialized` and `\dangling` on bytes with the `V_Or_Uninitialized` flags (bit-fields, unions, padding); their positive reductions; `frees` clauses |
| [`./rocq/EvalOpUnder.v`](./rocq/EvalOpUnder.v) | Under-approximation of a read (`find_offsm_under`), `wrap_size_t` |
| [`./rocq/Labels.v`](./rocq/Labels.v) | `\at` with `Here`, `Pre`, `Old`, `Post`, `LoopEntry`, `LoopCurrent`, `Init` and C labels; loop invariants; loop assigns |
| [`./rocq/SpecExt.v`](./rocq/SpecExt.v) | Active behaviors, statuses of behavior clauses and of `for b:` annotations, postconditions under `-eva-use-spec`, `assigns \from` against From, `\result` of a function without body |
| [`./rocq/LogicEvalExtApi.v`](./rocq/LogicEvalExtApi.v) | The 59 extracted operations |
| [`./rocq/LogicExtCompCertBridge.v`](./rocq/LogicExtCompCertBridge.v) | Bridge to CompCert `Floats`/`Float32`, `Memory` (`alloc`, `free`, `valid_block`) and `ClightBigstep` (`Sloop`, `Scall`) |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | `refute_buggy_*` and `fixed_*_satisfies_spec` for every live defect |
| [`./rocq/Extract.v`](./rocq/Extract.v) | One `Print Assumptions` per theorem, extraction directives |
| [`./rocq/verify.sh`](./rocq/verify.sh) | Six offline gates, writes [`./rocq/rocq_report.json`](./rocq/rocq_report.json) |
| [`./diff/run_diff.sh`](./diff/run_diff.sh) | Five-part differential suite in `framac-analysis:latest`, writes [`./diff/diff_report.json`](./diff/diff_report.json) |
| [`./diff/reproducers/`](./diff/reproducers/) | Reproducers, controls and variants of the live defects |
| [`./tests/test_logic_eval_ext_verified.py`](./tests/test_logic_eval_ext_verified.py) | Host unit tests and offline Docker integration tests |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted base, scope and modeling caveats |
| [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) | Image `logic-eval-ext-rocq:local`; the layers before `LABEL` are byte-identical to those of `logic-eval-verified` |

---

## What Is Proved

- **Floating-point classification.** The five classification predicates, computed as eval_terms.ml:2743-2751 computes them, are sound for every concrete float of the abstract interval, for single and double precision; the positive and the negative reductions of eval_terms.ml:2165-2201 keep every value that satisfies the literal. `\is_plus_infinity` holds exactly on `+inf`, never on a zero of either sign.
- **Reals.** Addition, subtraction, negation, scaling, division by a constant, `\abs`, `\min`, `\max` and the six relations are sound on rational intervals with optional bounds. A finite float has an exact real value, and `-0.` and `0.` denote the same real.
- **Extremum.** `\max(lo, hi, \lambda integer i; e)` with a real body is total, and its value contains the body at every point of the range, so it contains the maximum.
- **Lifetime.** The verified `\freeable` reads the lifetime of the base in the state of the label and is sound; `\allocable`, `\fresh`, `\initialized`, `\dangling`, their positive reductions and the effect of a `frees` clause are sound.
- **Under-approximation.** Every value of the verified `find_offsm_under` is returned by some read of the range.
- **Labels and loops.** `\at` over any label is sound when the abstract state of each label over-approximates the concrete one, and a missing label gives the top value. A status computed in an abstract loop head that contains the entry and is closed under an iteration is sound at every iteration; `loop assigns` havoc is sound.
- **Specifications.** The status of a behavior clause or of a `for b:` annotation is the status of `assumes ==> clause`; a postcondition checked under `-eva-use-spec` is valid only under the hypothesis that the body satisfies its `assigns`; a `\from` clause checked against the over-approximation of the assigned zone bounds the dependencies of every location the clause may assign; the value of `\result` of a function without body contains every result its `\from` clause allows.
- **CompCert 3.18.** The classification of the abstract interval agrees with `Binary.is_finite` and `Binary.is_nan` on the `float` and `float32` values of Clight; `Float.cmp Ceq` holds on the two zeros; `Mem.alloc` gives a freeable block and `Mem.free` removes the permission while the block stays valid; a loop invariant preserved by the body and the increment holds after every terminating `Sloop`, `loop assigns` holds on temporaries, and a property of every callee execution holds at `Scall`.

---

## Frama-C 34.0~beta Findings

Each defect was reproduced on `34.0~beta` and on master `438c6df4`, has a control that Eva handles correctly, a native run, a GitHub issue labelled `upstream-pending`, a `refute_buggy_*` theorem on the transcription of the upstream code and a `fixed_*_satisfies_spec` theorem.

| Stem | Class | Upstream location | Issue |
| :--- | :--- | :--- | :--- |
| `freeable_ignores_free` | Soundness | eval_terms.ml:2716-2718, builtins_malloc.ml:584-599 | [127](https://github.com/Harvester57/Frama-C-verification/issues/127) |
| `extremum_real_empty_range_crash` | Crash | eval_terms.ml:1665-1668, ival.ml:140 | [128](https://github.com/Harvester57/Frama-C-verification/issues/128) |
| `offsm_under_interval_misaligned` | Soundness | eval_op.ml:225-232 | [129](https://github.com/Harvester57/Frama-C-verification/issues/129) |
| `from_verify_under_assigns_zone` | Soundness | logic_inout.ml:148-159, 165-193 | [123](https://github.com/Harvester57/Frama-C-verification/issues/123) |
| `use_spec_post_valid_without_hyps` | Soundness | transfer_logic.ml:54-56, 81 | [124](https://github.com/Harvester57/Frama-C-verification/issues/124) |
| `per_behavior_unknown_assumes_active` | Soundness | transfer_logic.ml:398-401, transfer_specification.ml:423-424, 512 | [125](https://github.com/Harvester57/Frama-C-verification/issues/125) |
| `for_behavior_annot_raw_status` | Soundness | transfer_logic.ml:553-587 | [126](https://github.com/Harvester57/Frama-C-verification/issues/126) |

- `freeable_ignores_free`: `\freeable` is decided from `Dynamic_Alloc_Bases`, which keeps every base ever allocated; after `free(p)`, `!\freeable(\old(p))` is reported invalid and the caller's continuation becomes dead code.
- `extremum_real_empty_range_crash`: `\max(0, 19, \lambda integer i; (real)i / 2.0)` evaluates the body on the empty range `[0 .. -1]`; the arithmetic on bottom gives an integer value and `Ival.project_float` fails its assertion.
- `offsm_under_interval_misaligned`: the under-approximation of `ia[1 .. 9]` keeps the value of a binding that no read covers entirely; `\subset(ia[0], ia[1 .. 9])` is reported valid although `7` is not in the set.
- `from_verify_under_assigns_zone`: under `-from-verify-assigns`, `assigns *p \from \nothing` is validated when `p` may point to two variables, because the dependencies are looked up at the empty under-approximation of `*p`.
- `use_spec_post_valid_without_hyps`: under `-eva-use-spec f`, `ensures g == \old(g)` is reported valid with no hypothesis, while the body does `g++`.
- `per_behavior_unknown_assumes_active`: a behavior whose relational `assumes` is Unknown is treated as active; its `requires` and `ensures` are reported invalid although the behavior is never active. This is the same family as issue 93, on a path its proposed fix does not reach.
- `for_behavior_annot_raw_status`: `for never: assert a == 7;` is reported invalid although `never` is never active; same family as issue 93, at the emission of code annotations.

Nothing was filed upstream; packaging is decided with the owner, following [`../AGENTS.md`](../AGENTS.md).

Rejected leads (sound or only imprecise): signed-zero reductions, NaN and infinity predicates under `-warn-special-float none`, float locations reduced by double or real bounds, real overflow and underflow, integer-real comparisons near `2^53`, logic casts between float kinds, `\dangling` after `free` or out of scope, `\initialized` on bit-fields and unions, `\at` with `Pre`, `Here` and user predicates, `LoopEntry` and C labels (no state, so Unknown), the kernel expansion of `complete behaviors`, missing `assigns` (generated as `\nothing` with a warning), `\old` of a modified formal, the Cvalue `logic_assign` of `\from` clauses. `\valid(\old(p))` after `free` is reported valid; it is the family of issue 92 and is not claimed again.

---

## Reproducible Commands (Windows PowerShell)

Run from the repository root. Docker runs offline; nothing is bind-mounted.

```powershell
# 1. Build the proof image (one time)
docker build -t logic-eval-ext-rocq:local -f logic-eval-ext-verified/docker/Dockerfile.rocq logic-eval-ext-verified/docker

# 2. Live differential suite against Frama-C 34.0~beta (Parts A to E)
$cid = docker create --network=none --entrypoint bash framac-analysis:latest -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/diff && bash run_diff.sh"
try {
  docker cp "logic-eval-ext-verified/." "${cid}:/tmp/src"
  docker start -a $cid
  docker cp "${cid}:/tmp/work/diff/diff_report.json" logic-eval-ext-verified/diff/diff_report.json
} finally {
  docker rm -f $cid | Out-Null
}

# 3. Replay the proofs offline: stage the domain next to its two sibling theories
$stage = Join-Path $env:TEMP "logic-eval-ext-stage"
Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
New-Item -ItemType Directory -Force $stage | Out-Null
Copy-Item -Recurse logic-eval-ext-verified (Join-Path $stage "logic-eval-ext-verified")
foreach ($d in "ival-verified", "fval-verified") {
  New-Item -ItemType Directory -Force (Join-Path $stage $d) | Out-Null
  Copy-Item -Recurse (Join-Path $d "rocq") (Join-Path $stage "$d/rocq")
}
$cid = docker create --network=none --entrypoint bash logic-eval-ext-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/logic-eval-ext-verified/rocq && bash verify.sh"
try {
  docker cp "$stage/." "${cid}:/tmp/src"
  docker start -a $cid
  docker cp "${cid}:/tmp/work/logic-eval-ext-verified/rocq/rocq_report.json" logic-eval-ext-verified/rocq/rocq_report.json
} finally {
  docker rm -f $cid | Out-Null
}

# 4. Host tests and linters (the root pyproject.toml does not list this stage: name the path)
$env:PYTHONIOENCODING="utf-8"
python -m pytest logic-eval-ext-verified/tests -m unit
python -m ruff check logic-eval-ext-verified/tests logic-eval-ext-verified/diff/diff_runner.py
python -m ruff format --check logic-eval-ext-verified/tests logic-eval-ext-verified/diff/diff_runner.py
python -m mypy logic-eval-ext-verified/tests logic-eval-ext-verified/diff/diff_runner.py

# 5. Both offline Docker jobs through the test suite
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest logic-eval-ext-verified/tests -m integration
```

Gate 6 of `verify.sh` reads `../diff/diff_report.json` and fails when a witness classified `bug` is not confirmed there: run step 2 before step 3. For proof iteration, `.\tools\rocq_dev.ps1 check logic-eval-ext <File.v>` compiles one file in a warm offline container.

---

## Limitations

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for the scope and the modeling caveats. In short: the upstream transcriptions are short and local, their faithfulness rests on reading the cited lines and on the live reproducers; reals are rationals; the bridge reads CompCert floats and blocks, not a full Eva state; the stage is not listed in the root `pyproject.toml` or `README.md`.
