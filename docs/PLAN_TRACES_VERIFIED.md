# Architecture & Verification Plan: Formally Verified `Traces_core` (`traces-verified/`)

> **Status: COMPLETED (Shipped in [`../traces-verified/README.md`](../traces-verified/README.md))**
>
> Target: Frama-C `34.0~beta` Eva `Traces` domain (`traces_domain.ml` / `traces_domain.mli`, `-eva-domains traces`), formalized on the unified Track B stack of [`../AGENTS.md`](../AGENTS.md) and composed read-only over `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `ModelVerified`.

---

## 1. Architecture (`traces-verified/`)

### 1.1 Unified Track B Stack & Composition

- **Prover & Extraction Stack:** Rocq `9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, OCaml `5.5.2`, `zarith.1.14`, `dune` (`(lang dune 3.21)`, `(using rocq 0.11)`).
- **Docker Layer Cache Sharing:** [`../traces-verified/docker/Dockerfile.rocq`](../traces-verified/docker/Dockerfile.rocq) keeps byte-identical `RUN` layers before `LABEL` relative to [`../fval-verified/docker/Dockerfile.rocq`](../fval-verified/docker/Dockerfile.rocq), producing `traces-rocq:local`.
- **Read-Only Sibling Composition:** Theory `TracesVerified` (declared in [`../traces-verified/rocq/dune`](../traces-verified/rocq/dune)) composes read-only on:
  - `IvalVerified` ([`../ival-verified/README.md`](../ival-verified/README.md))
  - `FvalVerified` ([`../fval-verified/README.md`](../fval-verified/README.md))
  - `OffsetmapVerified` ([`../offsetmap-verified/README.md`](../offsetmap-verified/README.md))
  - `CvalueVerified` ([`../cvalue-verified/README.md`](../cvalue-verified/README.md))
  - `ModelVerified` ([`../model-verified/README.md`](../model-verified/README.md)) — specifically `ModelVerified.ModelTypes.base_set` (`CvalTypes.base_set`) for `Mem_exec` `relate`/`filter`/`reuse`/`overwrite` hooks
- **No Float Shim Required:** `TracesVerified` operates purely on integer node/statement/variable IDs, trace graphs, loop stacks, and `base_set`, reusing the byte-identical [`../traces-verified/rocq/zarith_shim.ml`](../traces-verified/rocq/zarith_shim.ml) copied from [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml).

### 1.2 Upstream Domain Structure

Frama-C `34.0~beta`'s `Traces_domain` (`frama-c-eva/core/domains/traces_domain.ml`, `1,307` LoC; `traces_domain.mli`, `66` LoC) builds an over-approximating trace CFG / automaton of execution paths reaching each program point:

- **Transitions (`transition`):** `Assign`, `Assume`, `EnterScope`, `LeaveScope`, `CallDeclared`, `Loop (stmt, start_node, sub_graph)`, and `Msg string` (including `Msg "join"`, `enter_loop`, `leave_loop`, `start_call`, `finalize_call`).
- **Loop stack (`loops`):** `Base (cur, g)` | `OpenLoop (stmt, start_node, last_iter, cur, cur_g, outer)` | `UnrollLoop (stmt, outer)`.
- **Abstract state (`state`):** `{ start; current; call_declared_function; globals; main_formals; all_edges_ever_created; all_loop_start }`, with `empty`, `top`, and external `or_bottom`.
- **CLI options:** `-eva-domains traces`, `-eva-traces-unroll-loop` (default `true`), `-eva-traces-unify-loop` (default `false`), `-eva-traces-dot FILENAME`, `-eva-traces-project`, `-eva-msg-key d-traces`.

---

## 2. Formalization Architecture (`traces-verified/rocq/`)

| Module | Scope |
| :--- | :--- |
| [`../traces-verified/rocq/TracesTypes.v`](../traces-verified/rocq/TracesTypes.v) | Node/event alphabet (`EvAssign`, `EvAssume`, `EvEnterScope`, `EvLeaveScope`, `EvCallDeclared`, `EvMsg`), transitions (`TrEvent`, `TrEps`, `TrLoop`), loop stacks (`LBase`, `LOpenLoop`, `LUnrollLoop`), abstract states (`TsBottom`, `TsGraph`, `TsTop`), and decidable equality. |
| [`../traces-verified/rocq/TracesGraph.v`](../traces-verified/rocq/TracesGraph.v) | Trace graph path acceptance `graph_path`, loop-stack concretization `gamma_loops`, abstract-state concretization `gamma_trace`, graph operations (`join`, `diff`, `is_included`, `shift`, `prune`, cycle-safe `epsilon_path`, `join_path`), and executable bounded acceptance `trace_accept_state` proved sound wrt `gamma_trace`. |
| [`../traces-verified/rocq/TracesDomain.v`](../traces-verified/rocq/TracesDomain.v) | Verified lattice (`bottom`, `top`, `empty`, `is_included`, `join`, `widen`, `widen_bounded`, `narrow`) and Eva domain transfer functions (`assign`, `assume`, `assume_opt`, `enter_scope`, `leave_scope`, `logic_assign`, `init_var`, `init_var_type`, `builtin`, `spec`, `start_call`, `start_call_safe`, `finalize_call`, `enter_loop`, `incr_loop_counter`, `leave_loop`, `relate`, `filter`, `reuse`, `overwrite`, `overwrite_join`, `post_analysis`), plus faithful `_upstream` bug models for all confirmed live and latent defects. |
| [`../traces-verified/rocq/TracesApi.v`](../traces-verified/rocq/TracesApi.v) | Non-dependent OCaml extraction interface exporting `111` `api_*` operations over `zarith_shim.ml`. |
| [`../traces-verified/rocq/TracesCompCertBridge.v`](../traces-verified/rocq/TracesCompCertBridge.v) | Upstream CompCert `3.18` instrumented `Clight` / `ClightBigstep` execution-trace bridge (`Sskip`, `Sset`, `Sassign`, `Ssequence`, `Sifthenelse`, `Sloop`, `Scall` / `eval_funcall`, `Mem_exec` replay) with zero manual CompCert mirrors. |
| [`../traces-verified/rocq/NegativeWitnesses.v`](../traces-verified/rocq/NegativeWitnesses.v) | Closed refutation (`refute_*`) and fixed-spec (`fixed_*_satisfies_spec`) theorems for all `10` confirmed live Frama-C `34.0~beta` defects (`#72`-`#81`) plus `7` latent design defects (`17` witness entries total). |
| [`../traces-verified/rocq/Extract.v`](../traces-verified/rocq/Extract.v) | `Print Assumptions` audit covering every `Theorem` across all `Traces*.v` and `NegativeWitnesses.v` files, plus OCaml extraction directives to `extracted/traces_core_rocq.{ml,mli}`. |

---

## 3. Live Audit Findings (Frama-C `34.0~beta`, GH `#72`-`#81`)

All `10` confirmed live defects were uncovered offline against `framac-analysis:latest` (`frama-c -eva -eva-domains traces` and `Eva__Traces_domain.D`) and tracked immediately as GitHub issues on `Harvester57/Frama-C-verification`:

1. **GH `#72` (`traces_base_is_included_drops_branch`):** `Loops.is_included` on `Base` ignores `g1 <= g2`; `join` silently drops concrete branch traces (`x = 3` omitted in regenerated `Eva.Traces_domain` project).
2. **GH `#73` (`traces_is_included_top_false`):** `Traces.top` uses sentinel `Base(-1, empty)` without a `c2 == top` guard in `is_included`, yielding `is_included empty top = false`.
3. **GH `#74` (`traces_unroll_open_join_corrupts_trace`):** `UnrollLoop <= OpenLoop` ignores `(c, g, last)` and `join_loops` forces `UnrollLoop`'s exit through `OpenLoop`'s current-iteration edges.
4. **GH `#75` (`traces_join_not_same_origin_crash`):** Lazy `all_edges_ever_created` ref allocation on `c == empty` causes `Traces.join` to abort with `Assert_failure` (`traces_domain.ml:703`) under `-eva-domains-function traces:f`.
5. **GH `#76` (`traces_unify_loop_rec_divergence`):** `-eva-traces-unify-loop` nests `Loop` inside shared `all_loop_start[stmt]` across recursive calls without widening `last`, diverging indefinitely.
6. **GH `#77` (`traces_rec_call_scope_shadowing`):** `start_call` emits `EnterScope` before formal `Assign` and ignores recursive depth-limit spec fallback, corrupting regenerated recursive projects (`\initialized(&n)` invalid alarm).
7. **GH `#78` (`traces_copy_edges_empty_exit_not_found`):** `copy_edges` never binds loop start node `s` in `cache`, raising `Not_found` when leaving an `OpenLoop` at `c = s`.
8. **GH `#79` (`traces_top_loop_ops_crash`):** Loop operations (`enter_loop`, `incr_loop_counter`, `leave_loop`, `widen`) do not guard `state == top` or `Base`/statement mismatch, corrupting `Top` or crashing with `Assert_failure`.
9. **GH `#80` (`traces_post_analysis_bottom_top_crash`):** `post_analysis` aborts with `Self.failure` (exit 4) instead of skipping cleanly when `-eva-traces-dot` or `-eva-traces-project` encounters `Bottom` or `Top`.
10. **GH `#81` (`traces_backward_epsilon_path`):** `copy_edges` DFS emits backward-numbered `Msg "join"` edges (`u -> join -> v` with `u > v`, e.g., `83 -> join -> 80`), which `Graph.epsilon_path` rejects due to its `Node.compare current stop <= 0` guard.

Seven additional latent/design defects (`traces_join_openloop_diff_start`, `traces_assume_none_pos`, `traces_overwrite_ignores_by`, `traces_join_call_declared_fatal`, `traces_incr_loop_counter_missing_backedge`, `traces_narrow_grows_above_first_arg`, `traces_epsilon_path_msg_conflation`) are formally refuted and proved fixed in [`../traces-verified/rocq/NegativeWitnesses.v`](../traces-verified/rocq/NegativeWitnesses.v).

---

## 4. Five-Part Differential Testing & Concrete Trace Oracle (`traces-verified/diff/`)

- **Part A (4-Way C99 Concrete Execution-Trace Oracle):** [`../traces-verified/diff/c99_traces_oracle.c`](../traces-verified/diff/c99_traces_oracle.c) (`40` strictly UB-free C99 programs, `180` concrete execution traces across branches, switches, loops, `break`/`continue`, `goto`, calls, function pointers, recursion, and `Mem_exec` replays) compiled 4 ways (`gcc`/`clang`, `-O2`/`-O0`) + ASan/UBSan byte-identical; exact NFA acceptance verified on both live Frama-C `-eva-domains traces` (4 configs) and extracted `Traces_core_rocq`.
- **Part B (Live Defect Reproducers + Upstream Contrasts):** Live replay of all `10` confirmed defects (`#72`-`#81`) via Frama-C CLI and `Eva__Traces_domain.D`, paired 1-to-1 with `_upstream` vs fixed `Traces_core_rocq` contrasts.
- **Part C (40 Seeded C99 Snippets):** `40` deterministic seeded snippets (`108` concrete execution traces, 4-way + ASan/UBSan clean) verified under live Frama-C (`default` and `-eva-slevel 8`) and extracted `Traces_core_rocq`.
- **Part D (API Coverage, Lattice/Transfer Laws, Direct OCaml):** `111/111` exported `api_*` operations exercised, `3,400` randomized lattice & transfer checks (`0` failures), and `12` direct `Eva__Traces_domain.D` checks (`0` failures).
- **Part E (Cross-Checks, Stress, Mutant Detection):** `-eva-traces-dot` Graphviz export checks (`5/5`), `-eva-traces-project` regeneration checks (`3/3`), `19` nested-loop / edge-case / latent-design stress checks (`0` failures), and negative-mutant detection.

---

## 5. Six-Gate Verification & TCB

[`../traces-verified/rocq/verify.sh`](../traces-verified/rocq/verify.sh) enforces the standard six offline gates (`source_hygiene`, `clean_build`, `assumption_audit`, `extraction_hygiene`, `ocaml_compile_and_smoke`, `negative_witnesses_and_report`) and emits [`../traces-verified/rocq/rocq_report.json`](../traces-verified/rocq/rocq_report.json). See [`../traces-verified/TCB_AUDIT.md`](../traces-verified/TCB_AUDIT.md) for the complete trusted computing base boundary and theorem inventory.
