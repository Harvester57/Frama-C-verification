# Architecture & Verification Plan: Formally Verified `SymbolicLocs_core` (`symbolic-locs-verified/`)

> **Status: COMPLETED (Shipped in [`../symbolic-locs-verified/`](../symbolic-locs-verified/README.md))**
>
> Isolated on branch `claude/symbolic-locs-verified` in worktree `../Frama-C-Verification-symbolic-locs`, cut from `main`. No existing `*-verified/` directory, root `README.md` or root `pyproject.toml` is modified.

---

## 0. Goal

`SymbolicLocs_core` is a Rocq `9.2.0` formal model and verified implementation of Frama-C `34.0~beta`'s symbolic locations abstract domain (`src/plugins/eva/domains/symbolic_locs.{mli,ml}`, `629` lines of `.ml`, `-eva-domains symbolic-locations`), built on the unified Track B stack ([`../AGENTS.md`](../AGENTS.md)), composed read-only over the sibling verified theories `(Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified)`, bridged directly to upstream CompCert `3.18` (`Clight` / `ClightBigstep`), extracted to OCaml `5.5.2`, and differentially tested against live Frama-C `34.0~beta` and a four-way `gcc` / `clang` C99 oracle.

---

## 1. Architecture (`symbolic-locs-verified/`)

### 1.1 Design Decisions ([`../symbolic-locs-verified/rocq/SymLocTypes.v`](../symbolic-locs-verified/rocq/SymLocTypes.v))

1. **Stack and staging.** [`../symbolic-locs-verified/docker/Dockerfile.rocq`](../symbolic-locs-verified/docker/Dockerfile.rocq) shares identical layers before `LABEL` with the sibling Track B domains (`symbolic-locs-rocq:local`). The three shim files are byte-identical copies of those of [`../fval-verified/rocq/`](../fval-verified/rocq/zarith_shim.ml).
2. **Keys (`sym_expr`).** One inductive type for constants, lvalues (`ELVar`, `ELMem`), `EAddrOf`, unary and binary operators and casts, with scalar type tags and volatile flags, a proved total order (`sym_expr_cmp`) and decidable equality.
3. **Concrete memory (`cmem`).** Cells `(base, offset)` holding `CvalTypes.cval_conc` values, and a liveness flag per base; `raw_eval` and `eval_addr` evaluate keys; `cm_write`, `cm_kill` and `cm_rename` model writes, scope exit or `free`, and the renaming of a recursive call.
4. **State (`sl_state`).** Four association lists sorted by key or base: values (`CvalTypes.cval`), zones (`ModelTypes.zone`), and the inverse maps `deps` and `syntactic_deps`, tied by `wf_state`.
5. **Concretization (`gamma_state`).** Every bound key evaluates in the concrete memory to a value of its abstract value, and its zone is a footprint of that evaluation (`key_valid`).
6. **Composition.** Abstract values and their lattice come from `CvalueVerified`, zones from `ModelVerified` and `OffsetmapVerified`; `EqualityVerified` is not a dependency.

### 1.2 Modular Proof Stack

1. [`../symbolic-locs-verified/rocq/SymLocTypes.v`](../symbolic-locs-verified/rocq/SymLocTypes.v): expressions, order, concrete semantics, zones, footprints, frame theorems, concretization.
2. [`../symbolic-locs-verified/rocq/SymLocState.v`](../symbolic-locs-verified/rocq/SymLocState.v): `sl_add_key`, `sl_remove_key`, `sl_kill`, `sl_remove_bases`, `sl_prune`, `sl_join`, `sl_widen`, `sl_narrow`, `sl_is_included`, with well-formedness and soundness.
3. [`../symbolic-locs-verified/rocq/SymLocDomain.v`](../symbolic-locs-verified/rocq/SymLocDomain.v): `sl_update`, `sl_assume`, `sl_extract`, `sl_assign`, `sl_logic_assign`, `sl_enter_scope`, `sl_leave_scope`, `sl_free`, `sl_overwrite`, `sl_start_call`, `sl_finalize_call`, `sl_filter`, `sl_rebuild`, `sl_reuse`, and the `_upstream` models of the live defects.
4. [`../symbolic-locs-verified/rocq/SymLocCompCertBridge.v`](../symbolic-locs-verified/rocq/SymLocCompCertBridge.v): lookup soundness for `Clight.eval_expr`, `Sset`, `Sassign` with a `Mem.store` frame, `Ssequence`, `Sifthenelse`, `Sloop` over `ClightBigstep.exec_stmt`, and three worked examples.
5. [`../symbolic-locs-verified/rocq/SymLocApi.v`](../symbolic-locs-verified/rocq/SymLocApi.v), [`../symbolic-locs-verified/rocq/NegativeWitnesses.v`](../symbolic-locs-verified/rocq/NegativeWitnesses.v), [`../symbolic-locs-verified/rocq/Extract.v`](../symbolic-locs-verified/rocq/Extract.v), [`../symbolic-locs-verified/rocq/verify.sh`](../symbolic-locs-verified/rocq/verify.sh): the extraction API, the formal refutations, and the 6-gate offline `verify.sh` that writes `rocq_report.json`.

### 1.3 Bug-Hunting Targets and Outcome

From reading Frama-C `34.0~beta`'s `symbolic_locs.ml`, then testing on the live analyzer:

| Target | Lines | Outcome |
| :--- | :--- | :--- |
| Mem_exec `filter` / `reuse`: keys replayed from a cached call | `407-414`, `583-605` | Confirmed live: `bug_memexec_stale_reuse` |
| `K2V.merge` with `decide = assert false` | `59-63`, `425-432` | Confirmed live (crash): `bug_memexec_merge_crash` |
| `v_deps` comment "TODO: handle free" | `215-220` | Confirmed live: `bug_free_dangling` |
| `finalize_call` returns `post` and ignores `recursion` | `547` | Confirmed live: `bug_recursive_finalize_stale` |
| `start_recursive_call` through `remove_variables` (syntactic only) | `343-349`, `538-545` | Confirmed live: `bug_recursive_start_stale` |
| `leave_scope` through `remove_variables` | `343-349`, `455-457` | Not a live defect (the cvalue domain sees an escaping address first): `precond_leave_scope_syntactic` |
| Weak update of an lvalue whose address depends on the written zone | `357-372` | Guarded upstream: `precond_assign_self_reference` |
| `widen` keeps a zone without a value | `311-314` | Invariant break without an observed wrong result: `cand_widen_orphan_zone` |
| Bit-field width, signedness, signed zeros, casts in keys | | Sound on live Frama-C; covered by Part E on the model |

---

## 2. Execution

| Phase | Deliverables (strictly in worktree `../Frama-C-Verification-symbolic-locs`) |
| :--- | :--- |
| 0 | `docker/Dockerfile.rocq`, `rocq/dune`, `rocq/dune-project`, shims, `rocq/SymLocTypes.v` |
| 1 | `rocq/SymLocState.v`, `rocq/SymLocDomain.v` |
| 2 | Live bug hunt on Frama-C `34.0~beta`, C reproducers checked with `gcc`, `clang`, ASan and UBSan |
| 3 | `rocq/NegativeWitnesses.v`, `rocq/SymLocCompCertBridge.v` |
| 4 | `rocq/SymLocApi.v`, `rocq/Extract.v`, `rocq/extracted/`, `rocq/verify.sh`, `rocq/rocq_report.json` |
| 5 | `diff/c99_symbolic_locs_oracle.c`, `diff/diff_probe.ml`, `diff/run_diff.sh`, `diff/diff_report.json` |
| 6 | `tests/test_symbolic_locs_verified.py`, `README.md`, `TCB_AUDIT.md`, this plan, GitHub issues 57 to 61 |

---

## 3. Final Shipped Results

- **Rocq proof stack ([`../symbolic-locs-verified/rocq/rocq_report.json`](../symbolic-locs-verified/rocq/rocq_report.json)):** `5,300` lines across `7` `.v` files; `289` proved statements (`166` Theorems + `123` Lemmas), `0` `Admitted`, `0` custom axioms, `6/6` `verify.sh` gates passed.
- **Axiom audit:** `67` theorems closed under the global context, `84` with the 4 standard `Stdlib.Reals` axioms only (inherited from the Flocq-based concretization of abstract values, in the core files as well as in the bridge), `15` with those and the CompCert `Events` parameters (bridge only), `0` unexpected axioms.
- **Extraction:** `85` `api_*` values extracted to `symbolic_locs_core_rocq.ml` (`2,964` lines) and `symbolic_locs_core_rocq.mli` (`779` lines) with `0` `Obj.magic`, `0` `assert false`, `0` `==` and `0` mutable refs.
- **Negative witnesses (`8` entries, `24` theorems):** `bug_memexec_stale_reuse`, `bug_memexec_merge_crash`, `bug_free_dangling`, `bug_recursive_finalize_stale`, `bug_recursive_start_stale`, `precond_leave_scope_syntactic`, `precond_assign_self_reference`, `cand_widen_orphan_zone`.
- **Differential campaign ([`../symbolic-locs-verified/diff/diff_report.json`](../symbolic-locs-verified/diff/diff_report.json)):** C99 oracle of `26,268` lines (4-way byte-identical, ASan/UBSan clean) with `300` memory scenarios; `5` live reproducers, all reproduced with the domain and sound with the cvalue control; `60` seeded snippets over `180` Frama-C runs with `0` unsound results; `10` lattice laws on the installed `Eva__Symbolic_locs.D`; Part E on the extracted `Symbolic_locs_core_rocq` (`4,800` width conversions, `14,348` binary operations, `1,872` reads equal to C, `3,990` key checks, `0` failures, no-kill mutant caught, all 5 live defects reproduced by the `_upstream` models and absent from the verified functions).
- **Tracking.** Per [`../AGENTS.md`](../AGENTS.md) Section 1, no upstream bug report is created in this repository; the five defects are GitHub issues [57](https://github.com/Harvester57/Frama-C-verification/issues/57), [58](https://github.com/Harvester57/Frama-C-verification/issues/58), [59](https://github.com/Harvester57/Frama-C-verification/issues/59), [60](https://github.com/Harvester57/Frama-C-verification/issues/60) and [61](https://github.com/Harvester57/Frama-C-verification/issues/61).
