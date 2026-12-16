# `Traces_core`: Formally Verified Model of the Eva Traces Domain

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** An abstract state is bottom, top or a record holding a start node, a loop stack and bookkeeping lists; a loop stack carries trace graphs, a graph is a list of edges between integer nodes, and an edge is labelled by an event, an epsilon or a nested loop. Events are assignment, assumption, scope entry, scope exit, declared call and message.
>
> **Central types:** `trace_state` (inductive type, `3` constructors, [`TracesTypes.v`](./rocq/TracesTypes.v)); `trace_event` (inductive type, `6` constructors, [`TracesTypes.v`](./rocq/TracesTypes.v)); `transition` (inductive type, `3` constructors, [`TracesTypes.v`](./rocq/TracesTypes.v)); `loops` (inductive type, `3` constructors, [`TracesTypes.v`](./rocq/TracesTypes.v)).
>
> **Limits of the model:**
>
> - Event payloads (statements, lvalues, types, expressions, functions, variables) are integer identifiers; their syntax is not modelled. (`trace_event` in [`TracesTypes.v`](./rocq/TracesTypes.v))
> - The result of the post-analysis export is the graph of the state, a skipped marker or a crash marker; no C code is generated from a graph. (`post_analysis_result` in [`TracesDomain.v`](./rocq/TracesDomain.v))
>
> **Operations:** `95` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `16` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `1` class A1, `4` class B, `70` class C; `20` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*).
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-14`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

`Traces_core` is a Rocq `9.2.0` formalization of the "traces" abstract domain of Frama-C `34.0~beta` Eva (`frama-c-eva/core/domains/traces_domain.ml`, option `-eva-domains traces`). It models the trace event alphabet (`EvAssign`, `EvAssume`, `EvEnterScope`, `EvLeaveScope`, `EvCallDeclared`, `EvMsg`), trace graphs (`TrEvent`, `TrEps`, `TrLoop`), loop-stack representations (`LBase`, `LOpenLoop`, `LUnrollLoop`), lattice operations (`bottom`, `top`, `empty`, `is_included`, `join`, `widen`, `widen_bounded`, `narrow`), statement/scope/call/loop transfers (`assign`, `assume`, `enter_scope`, `leave_scope`, `logic_assign`, `init_var`, `init_var_type`, `builtin`, `spec`, `start_call`, `start_call_safe`, `finalize_call`, `enter_loop`, `incr_loop_counter`, `leave_loop`, `post_analysis`), and `Mem_exec` hooks (`relate`, `filter`, `reuse`, `overwrite`, `overwrite_join`) composed over `ModelVerified.ModelTypes.base_set`. It is proved sound with respect to concrete execution-trace acceptance `gamma_trace`, extracted to OCaml `5.5.2`, bridged directly to upstream CompCert `3.18` `Clight` / `ClightBigstep` (zero manual CompCert mirrors), and tested differentially against live Frama-C `34.0~beta` and a 4-way C99 concrete execution-trace oracle. It follows the unified Track B stack of [`../AGENTS.md`](../AGENTS.md).

The differential and oracle figures below come from [`./diff/diff_report.json`](./diff/diff_report.json) (written by [`./diff/run_diff.sh`](./diff/run_diff.sh)), and the Rocq proof gates are checked by [`./rocq/verify.sh`](./rocq/verify.sh) and [`./tests/test_traces_verified.py`](./tests/test_traces_verified.py).

---

## File Index

| File | Role |
| :--- | :--- |
| [`./rocq/TracesTypes.v`](./rocq/TracesTypes.v) | Event alphabet, transitions (`TrEvent`, `TrEps`, `TrLoop`), loop stacks (`LBase`, `LOpenLoop`, `LUnrollLoop`), abstract states (`TsBottom`, `TsGraph`, `TsTop`), and decidable equality |
| [`./rocq/TracesGraph.v`](./rocq/TracesGraph.v) | Path acceptance `graph_path`, loop-stack concretization `gamma_loops`, state concretization `gamma_trace`, graph operations (`join`, `diff`, `is_included`, `shift`, `prune`, cycle-safe `epsilon_path`, `join_path`), and executable bounded acceptance `trace_accept_state` |
| [`./rocq/TracesDomain.v`](./rocq/TracesDomain.v) | Verified lattice and Eva domain transfer functions, `Mem_exec` hooks over `ModelVerified.ModelTypes.base_set`, and faithful `_upstream` models for all confirmed live and latent defects |
| [`./rocq/TracesApi.v`](./rocq/TracesApi.v) | Non-dependent OCaml extraction interface exporting `111` `api_*` operations |
| [`./rocq/TracesCompCertBridge.v`](./rocq/TracesCompCertBridge.v) | Instrumented `Clight` / `ClightBigstep` execution-trace bridge over upstream CompCert `3.18` (`Sskip`, `Sbreak`, `Scontinue`, `Sreturn`, `Sset`, `Sassign`, `Sbuiltin`, `Ssequence`, `Sifthenelse`, `Sloop`, `Scall` / `eval_funcall`, recursion, `Mem_exec` replay) |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | Closed refutation (`refute_*`) and fixed-spec (`fixed_*_satisfies_spec`) theorems for all `10` confirmed live Frama-C `34.0~beta` defects (`#72`-`#81`) plus `7` latent design defects (`17` witness entries total) |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` audit for all `172` Theorems and OCaml extraction directives |
| [`./rocq/extracted/traces_core_rocq.ml`](./rocq/extracted/traces_core_rocq.ml), [`./rocq/extracted/traces_core_rocq.mli`](./rocq/extracted/traces_core_rocq.mli) | Committed OCaml extraction (`2,210` and `602` lines; zero `Obj.magic`, zero `assert false`, zero `==`, zero mutable references) |
| [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) | Zarith shim, byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) |
| [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json) | Six-gate offline Rocq verification script and machine-readable proof report (`197` proved statements, `0` `Admitted`, `0` custom axioms) |
| [`./diff/c99_traces_oracle.c`](./diff/c99_traces_oracle.c) | 4-way (`gcc`/`clang`, `-O2`/`-O0`) + ASan/UBSan concrete execution-trace C99 oracle (`40` programs, `180` concrete traces) |
| [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json) | 5-part (Parts A-E) differential probe and machine-readable report |
| [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) | Image `traces-rocq:local` (byte-identical `RUN` layers before `LABEL` relative to [`../fval-verified/docker/Dockerfile.rocq`](../fval-verified/docker/Dockerfile.rocq)) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base audit |
| [`./tests/test_traces_verified.py`](./tests/test_traces_verified.py) | Host unit tests and offline Docker integration tests |
| [`../docs/PLAN_TRACES_VERIFIED.md`](../docs/PLAN_TRACES_VERIFIED.md) | Architecture and verification plan |

---

## Scope: 111 Exported Operations

[`./rocq/TracesApi.v`](./rocq/TracesApi.v) exports `111` `api_*` operations, all exercised by [`./diff/diff_probe.ml`](./diff/diff_probe.ml):

| Group | Count | Operations |
| :--- | ---: | :--- |
| Constants and constructors | 32 | `api_node_{start,dumb}`, `api_msg_{join,enter_loop,leave_loop,start_call,finalize_call,init_var,init_var_type,logic_assign,builtin,spec}`, `api_ev_{assign,assume,enter_scope,leave_scope,call_declared,msg}`, `api_sk_{global,formal,local,result}`, `api_tr_{event,eps,loop}`, `api_{lbase,lopen_loop,lunroll_loop,mk_graph_state}`, `api_bs_{bottom,fin,top}` |
| Equality and inspection | 14 | `api_{event,transition,edge,loops,state}_eqb`, `api_is_{bottom,top,declared_call}`, `api_state_{start,loops,globals,main_formals}`, `api_loops_current_{node,graph}` |
| Graph operations and acceptance | 17 | `api_graph_{empty,singleton,add_edge,join,diff,is_included,succs,is_empty,max_node,shift,epsilon_path,reachable_nodes,prune}`, `api_join_path`, `api_accepts_{graph,loops,trace}` |
| Verified lattice and Eva transfers | 26 | `api_{bottom,top,empty,is_included,join,widen,narrow}`, `api_{add_event,assign,assume,enter_scope,leave_scope,logic_assign,init_var,init_var_type,builtin,spec,start_call,finalize_call,enter_loop,incr_loop_counter,leave_loop}`, `api_{relate,filter,reuse,overwrite}` |
| Upstream models and safe companions | 22 | `api_{graph_epsilon_path,loops_is_included,is_included,loops_join,join,widen,narrow,incr_loop_counter,leave_loop,enter_loop,reuse,widen_unify,start_call,post_analysis,assume,overwrite}_upstream`, `api_{state_loop_depth,widen_bounded,start_call_safe,post_analysis,assume_opt,overwrite_join}` |

---

## Summary of Verified & Differential Results

From [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (offline 6-gate `verify.sh` in `traces-rocq:local`, `29.599` s) and [`./diff/diff_report.json`](./diff/diff_report.json) (offline run inside `framac-analysis:latest`, Frama-C `34.0~beta`, OCaml `5.5.2`, seed `42`):

| Stage / Part | Check | Result |
| :--- | :--- | :--- |
| **Rocq 6-gate verification** | `7` `.v` files (`5,598` LoC), `172` Theorems + `25` Lemmas (`197` proved statements) | `6/6` gates passed; `0` `Admitted`; `172/172` `Print Assumptions` audited (`142` closed, `30` CompCert/`Stdlib.Reals`-only, `0` unexpected axioms); `17` negative witnesses (`10/10` confirmed live + `7` latent design) |
| **Part A (C99 trace oracle)** | `40` UB-free C99 programs, `180` concrete traces (`181` output lines), 4-way + ASan/UBSan byte-identical | Live Frama-C NFA acceptance: `180/180` (`default`), `102/102` (`-eva-slevel 16`), `102/102` (`-eva-no-traces-unroll-loop`), `102/102` (`-eva-traces-unify-loop`); extracted `Traces_core_rocq` concrete-trace join round-trip: `180/180` |
| **Part B (Live defects + contrasts)** | Replay of all `10` confirmed live Frama-C `34.0~beta` defects (`#72`-`#81`) via CLI and `Eva__Traces_domain.D` + `_upstream` vs fixed contrasts | `10/10` live defects reproduced (explicit sound controls checked for `#72` and `#76`, direct CLI/OCaml checks for the remaining 8); `10/10` `_upstream` models reproduce and verified `Traces_core_rocq` fixes |
| **Part C (40 seeded C99 snippets)** | `40` seeded snippets (`108` concrete traces), 4-way + ASan/UBSan clean | Live Frama-C NFA acceptance: `108/108` (`default`) and `108/108` (`-eva-slevel 8`); extracted `Traces_core_rocq` concrete-trace join round-trip: `108/108` |
| **Part D (API, lattice & direct Eva)** | `111/111` exported `api_*` ops, `3,400` randomized lattice/transfer checks, `12` direct `Eva__Traces_domain.D` checks | `0` missing/unexpected ops, `0` randomized law failures, `0` direct Eva failures |
| **Part E (Cross-checks & stress)** | `5` `-eva-traces-dot` exports, `3` `-eva-traces-project` regenerations, `19` stress/edge/design checks, negative mutant check | `5/5` DOT valid, `3/3` project clean, `19/19` stress checks passed, negative mutant caught |

---

## Confirmed Frama-C `34.0~beta` `Traces_domain` Defects (10)

All defects are tracked as GitHub issues on `Harvester57/Frama-C-verification` (zero ad-hoc upstream bug report files in this repository, per Section 1 of [`../AGENTS.md`](../AGENTS.md)):

| # | GitHub | Defect ID | Upstream Location | Summary |
| ---: | :--- | :--- | :--- | :--- |
| 1 | `#72` | `traces_base_is_included_drops_branch` | `traces_domain.ml:357-358,700-701` | `Loops.is_included` on `Base` ignores `g1 <= g2`; `join` silently drops concrete branch traces (`Assign: x = 3` omitted in regenerated `Eva.Traces_domain` project) |
| 2 | `#73` | `traces_is_included_top_false` | `traces_domain.ml:542,674-681,352-358` | `Traces.top` uses sentinel `Base(-1, empty)` without a `c2 == top` check in `is_included`, yielding `D.is_included (D.empty ()) D.top = false` |
| 3 | `#74` | `traces_unroll_open_join_corrupts_trace` | `traces_domain.ml:376-377,504-509` | `UnrollLoop <= OpenLoop` ignores `(c, g, last)` and `join_loops` forces `UnrollLoop`'s exit through `OpenLoop`'s current-iteration edges |
| 4 | `#75` | `traces_join_not_same_origin_crash` | `traces_domain.ml:541,643,683-687,703,1257-1266` | Lazy `all_edges_ever_created` ref allocation on `c == empty` triggers `Assert_failure` (exit `125`) in `Traces.join` under `-eva-domains-function traces:f` |
| 5 | `#76` | `traces_unify_loop_rec_divergence` | `traces_domain.ml:757-768,1223-1229,1243-1249` | `-eva-traces-unify-loop` embeds `Loop` into shared `all_loop_start[stmt]` across recursive calls without widening `last`, causing unbounded divergence |
| 6 | `#77` | `traces_rec_call_scope_shadowing` | `traces_domain.ml:1140-1154,951-965` | `start_call` emits `EnterScope` before formal `Assign` and ignores recursive depth-limit spec fallback, corrupting regenerated projects (`\initialized(&n)` invalid alarm) |
| 7 | `#78` | `traces_copy_edges_empty_exit_not_found` | `traces_domain.ml:646-672,1253` | `copy_edges` never binds loop start node `s` in `cache`, raising uncaught `Not_found` when exiting an `OpenLoop` at `c = s` |
| 8 | `#79` | `traces_top_loop_ops_crash` | `traces_domain.ml:757-768,1210-1255` | `enter_loop`, `incr_loop_counter`, `leave_loop`, and `widen` omit `Top`/`Base`/statement guards, corrupting `Top` or crashing with `Assert_failure` |
| 9 | `#80` | `traces_post_analysis_bottom_top_crash` | `traces_domain.ml:1288-1299` | `post_analysis` aborts with `Self.failure` (exit `4`) instead of skipping when `-eva-traces-dot` or `-eva-traces-project` sees `Bottom` or `Top` |
| 10 | `#81` | `traces_backward_epsilon_path` | `traces_domain.ml:278-290,646-672` | `copy_edges` DFS emits backward-numbered `Msg "join"` edges (`u -> join -> v` with `u > v`, e.g. `83 -> join -> 80`), which `Graph.epsilon_path` rejects via `Node.compare current stop <= 0` |

---

## Reproducing Locally (Offline Docker)

All Docker runs execute offline (`--network=none`) via `docker create` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` into a writable `/tmp/work` copy (never `-v` bind mounts on OneDrive).

```powershell
# Host unit tests (fast, no Docker required)
pytest traces-verified/tests/test_traces_verified.py

# Lint and typecheck
ruff check traces-verified/tests/test_traces_verified.py
ruff format --check traces-verified/tests/test_traces_verified.py
mypy traces-verified/tests/test_traces_verified.py

# Full offline Docker differential integration test
$env:FRAMAC_DOCKER_TESTS = "1"
pytest traces-verified/tests/test_traces_verified.py
```
