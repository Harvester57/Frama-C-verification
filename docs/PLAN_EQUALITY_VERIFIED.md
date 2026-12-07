# Architecture & Verification Plan: Formally Verified `Equality_core` (`equality-verified/`)

> **Status: COMPLETED (Shipped in [`../equality-verified/`](../equality-verified/README.md))**
>
> Isolated on branch `claude/equality-verified` in worktree `../Frama-C-Verification-equality` with strict zero overlap against `main` and `claude/multidim-verified`.

---

## 0. Goal

`Equality_core` is a Rocq `9.2.0` formal model and verified implementation of Frama-C `34.0~beta`'s symbolic expression equality abstract domain (`src/plugins/eva/domains/equality/equality.{mli,ml}` + `equality_domain.{mli,ml}`, `974` LoC, `-eva-domains equality`), built on the unified Track B stack ([`../AGENTS.md`](../AGENTS.md)), composed over sibling verified theories `(Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified)`, bridged directly to upstream CompCert `3.18` (`Clight` / `ClightBigstep`), extracted to OCaml `5.5.2`, and differentially tested against live Frama-C `34.0~beta` (`Eva__Equality` + `-eva-domains equality`) and a four-way `gcc`/`clang` C99 oracle.

---

## 1. Architecture (`equality-verified/`)

### 1.1 Frozen Design Decisions (Phase 0, [`../equality-verified/rocq/EqTypes.v`](../equality-verified/rocq/EqTypes.v))

1. **Stack and staging.** [`../equality-verified/docker/Dockerfile.rocq`](../equality-verified/docker/Dockerfile.rocq) shares identical `RUN` layers before `LABEL` with sibling Track B domains (`equality-rocq:local`). `zarith_shim.ml` is a byte-identical copy of [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml).
2. **Symbolic expressions (`sym_expr`).** Single inductive AST with integer/float constants (floats represented by exact IEEE-754 bit patterns so `+0.0` vs `-0.0` and `NaN` are bit-level distinct), lvalues (`ELVar`, `ELMem`), address-of (`EAddrOf`), unary/binary/cast ops, scalar type tags, and volatile flags. Equipped with a proved strict total order (`sym_expr_cmp`) and decidable equality.
3. **Partitions (`eq_class`, `eq_set`).** Equivalence classes are canonical strictly ascending lists of `sym_expr` of length `>= 2` (`Trivial | NonTrivial`). Partitions `eq_set` are lists of pairwise-disjoint `eq_class` sorted by head element (`wf_eq_set`).
4. **Concretization (`gamma_eq_set`, `gamma_eq_domain`).** Every pair `e1, e2` in the same class evaluates to identical bit-level `option cval` under `eval_sym_expr st`. Bit-level `cval` explicitly distinguishes IEEE-754 `-0.0` vs `+0.0`, `NaN`, and signed/unsigned integer types.
5. **Memory footprints (`dep_map`, `expr_deps`).** Composes directly over `ModelVerified.ModelTypes.zone` and `ModelVerified.MemoryZone`, with frame separation (`eval_sym_expr_frame`) proved in `EqTypes.v`.
6. **Domain state (`eq_domain_state`).** Triple `(eds_eqs, eds_deps, eds_modified)` mirroring Frama-C's `Equality_domain.Internal`.

### 1.2 Modular Proof Stack

1. [`../equality-verified/rocq/EqTypes.v`](../equality-verified/rocq/EqTypes.v) (frozen): AST, strict total order, bit-level concrete semantics, C99 `==`, dependency footprints, frame theorem, partitions, concretization.
2. [`../equality-verified/rocq/EqPartition.v`](../equality-verified/rocq/EqPartition.v): Mirrors `Equality` (`eq_pair`, `eq_mem`, `eq_add`, `eq_remove`, `eq_union`, `eq_inter`, `eq_intersects`, `eq_subset`, `eq_filter`, `eq_choose`, `eq_cardinal`) and `Equality.Set` (`eqs_empty`, `eqs_is_empty`, `eqs_find`, `eqs_contains`, `eqs_mem`, `eqs_unite`, `eqs_union`, `eqs_inter`, `eqs_subset`, `eqs_remove`, `eqs_kill_zone`), proving all partition invariants and lattice laws.
3. [`../equality-verified/rocq/EqDomain.v`](../equality-verified/rocq/EqDomain.v): Mirrors `equality_domain.ml`: `eqd_assign`, `eqd_assume_eq`, `eqd_find_equivalents`, `eqd_substitute`, `eqd_kill_zone`, `eqd_join`, `eqd_narrow`, `eqd_widen`, `eqd_enter_scope`, `eqd_leave_scope`, `eqd_start_call`, `eqd_finalize_call`, plus upstream-variant models for differential bug reproduction.
4. [`../equality-verified/rocq/EqCompCertBridge.v`](../equality-verified/rocq/EqCompCertBridge.v): Direct upstream CompCert `3.18` bridge (`compcert.lib.{Integers,Floats}`, `compcert.common.{Values,Memory}`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`), proving Clight expression equivalence preservation across `Sset`, `Sassign` (with `Mem.store` frame separation), `Ssequence`, `Sifthenelse` (`Oeq` guard soundness with float `-0.0` / integer-width preconditions), and `Sloop`.
5. [`../equality-verified/rocq/EqApi.v`](../equality-verified/rocq/EqApi.v), [`../equality-verified/rocq/NegativeWitnesses.v`](../equality-verified/rocq/NegativeWitnesses.v), [`../equality-verified/rocq/Extract.v`](../equality-verified/rocq/Extract.v), [`../equality-verified/rocq/verify.sh`](../equality-verified/rocq/verify.sh): Non-dependent `EQUALITY_CORE` OCaml extraction API, formal refutations for live/design findings, and 6-gate offline `verify.sh` -> `rocq_report.json`.

### 1.3 High-Value Upstream Bug-Hunting Targets

From static inspection of Frama-C `34.0~beta`'s `equality.ml`, `equality_domain.ml`, and `hcexprs.ml`:

1. **`&a[i]` / `&p->f` stale address-of equality on `KModified` (`equality.ml:248-252`, `hcexprs.ml:64-67,136-137`):** `syntactic_lvalues (&a[i])` registers `a[i]` in `addr_deps` (not `read`). When `i` is modified (`KModified`), `Equality.Set.remove Modified a[i]` skips `addr_deps` (only processed for `Deleted`), potentially leaving `p == &a[i]` alive after `i` changes.
2. **Bitfield assignment truncation (`equality_domain.ml:386-400`):** `assign_eq` records `lv == e` for scalar lvalues; test whether bitfield writes truncate `e` while storing `lv == e`.
3. **Replacement in `Equality.Set.remove` + `Deps` staleness (`equality.ml:215-270`, `equality_domain.ml:266-278`):** When `p == q` and `r == *p` and `p` is modified, check whether replacement introduces lvalues not tracked in `Deps`.
4. **IEEE-754 `-0.0 == +0.0`, `NaN`, signed/unsigned casts, pointer comparisons (`equality_domain.ml:295-315,454-478`):** Test `assume` and `assign` across floats, negative zero, NaN, promotions, and pointer equality.
5. **Interprocedural `ISFormals`/`ISEmpty` + `unscope` / recursion (`equality_domain.ml:261-265,480-515`):** `kill Deleted` subtracts from `modified_zone`, interacting with `finalize_call`.
6. **`Equality.Set.equal` vs `Equality.Set.subset` cache name (`equality.ml:106,115`):** Both pass `PersistentCache "Equality.Set.subset"`.

---

## 2. Phased Swarm Execution

| Phase | Worker | Deliverables (strictly in worktree `../Frama-C-Verification-equality`) |
| :--- | :--- | :--- |
| 0 | coordinator | `docker/Dockerfile.rocq`, `rocq/dune`, `rocq/dune-project`, `rocq/zarith_shim.ml`, `rocq/EqTypes.v`, `docs/PLAN_EQUALITY_VERIFIED.md` |
| 1 | `partition-prover` | `rocq/EqPartition.v` |
| 1 | `oracle-diff-hunter` | `diff/c99_equality_oracle.c`, live Frama-C `34.0~beta` bug hunting (`Eva__Equality` + `-eva-domains equality`), `diff/diff_probe.ml`, `diff/run_diff.sh` |
| 2 | `domain-api-prover` | `rocq/EqDomain.v`, `rocq/EqApi.v` |
| 2 | `compcert-prover` | `rocq/EqCompCertBridge.v` |
| 3 | `domain-api-prover` | `rocq/NegativeWitnesses.v`, `rocq/Extract.v`, `rocq/verify.sh`, `rocq/extracted/`, `rocq/rocq_report.json` |
| 3 | `oracle-diff-hunter` | Part E extracted `Equality_core_rocq` differential hook-in (`diff/diff_probe.ml`, `diff/run_diff.sh`, `diff/diff_report.json`) |
| 4 | `partition-prover` | `tests/test_equality_verified.py`, `README.md`, `TCB_AUDIT.md`, final `docs/PLAN_EQUALITY_VERIFIED.md` |

---

## 3. Final Shipped Results

- **Rocq proof stack ([`../equality-verified/rocq/rocq_report.json`](../equality-verified/rocq/rocq_report.json)):** `7,784` lines across `7` `.v` files; `356` proved statements (`217` Theorems + `139` Lemmas), `0` `Admitted`, `0` custom axioms, `6/6` `verify.sh` gates passed.
- **Axiom audit:** `185` theorems `Closed under the global context` (100% of `EqTypes`, `EqPartition`, `EqDomain`, `EqApi`, `NegativeWitnesses`, plus `9` in `EqCompCertBridge`), `20` `Stdlib.Reals`-only (`EqCompCertBridge`), `12` `Stdlib.Reals` + CompCert `Events` parameters (`EqCompCertBridge`), `0` unexpected axioms.
- **Extraction:** `86` `api_*` values extracted to `equality_core_rocq.ml` (`3,034` LoC) and `equality_core_rocq.mli` (`2,116` LoC) with `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs, and `0` float primitives.
- **Negative witnesses (`7` entries, `17` closed theorems):** `bug_stale_addrof_kill`, `bug_recursive_unscope_diff`, `bug_union_partition_corrupt`, `bug_choose_empty_dep_only`, `bug_recursive_subst_finalize`, `precond_float_signed_zero_eq`, `precond_volatile_non_equality`.
- **Differential campaign ([`../equality-verified/diff/diff_report.json`](../equality-verified/diff/diff_report.json)):** `84` C99 oracle programs (`8,009` value checks, 4-way byte-identical, ASan/UBSan clean), `100` seeded snippets (`10,000` records, `0` UB drops), `2,200` direct `Eva__Equality.Set` law checks, and Part E on extracted `Equality_core_rocq` (`4,200` partition law checks, `6,000` concrete soundness checks, `0` failures, all 4 live bugs fixed by verified ops and reproduced by `_upstream` variants). Per [`../AGENTS.md`](../AGENTS.md) Section 1, no upstream bug report is created in this repository.
