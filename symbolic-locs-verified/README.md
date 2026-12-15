# `SymbolicLocs_core`: Formally Verified Model of the Eva Symbolic Locations Domain

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A state of maps keyed by symbolic expressions (constants, scalar variables, dereferences, address-of, operators and casts): a value per key, a dependency zone per key, and reverse indexes from bases to keys. Operations add, remove and invalidate keys and join states, and a concrete evaluator gives the expressions a value in a memory of cells.
>
> **Central types:** `sym_expr` (inductive type, `8` constructors, [`SymLocTypes.v`](./rocq/SymLocTypes.v)); `sl_state` (record, `4` fields, [`SymLocTypes.v`](./rocq/SymLocTypes.v)); `val_entry` (record, `3` fields, [`SymLocDomain.v`](./rocq/SymLocDomain.v)); `cmem` (record, `2` fields, [`SymLocTypes.v`](./rocq/SymLocTypes.v)).
>
> **Limits of the model:**
>
> - Key expressions have integer and float constants, scalar variables, dereferences, address-of, unary and binary operators and casts; struct fields and array indices are not constructors. (`sym_expr` in [`SymLocTypes.v`](./rocq/SymLocTypes.v))
> - Field and index offsets of the raw syntax are lowered to pointer additions; bitfields and fields not aligned on a byte are rejected. (`lower_cexp_tagged` in [`SymLocsCexp.v`](./rocq/SymLocsCexp.v))
> - Types attached to keys are an integer with width and signedness, a float or a pointer; aggregate types are not constructors. (`scalar_ty` in [`SymLocTypes.v`](./rocq/SymLocTypes.v))
> - The update, assume and assign transfers take entries of key, abstract value and dependency zone supplied by the caller. (`api_update` in [`SymLocApi.v`](./rocq/SymLocApi.v))
>
> **Operations:** `115` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `6` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `7` class A2, `15` class B, `88` class C; `5` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). Analyses also call `4` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-14` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

`SymbolicLocs_core` is a Rocq `9.2.0` model and verified implementation of Frama-C `34.0~beta`'s symbolic locations abstract domain (`src/plugins/eva/domains/symbolic_locs.{mli,ml}`, `629` lines of `.ml`, `-eva-domains symbolic-locations`). The domain remembers the value of imprecise lvalues such as `t[i]` or `*p` when the possible values of `i` or `p` are imprecise. The model is composed read-only over six sibling verified theories (`HptmapVerified`, `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`) using `HptmapVerified` canonical Patricia trees with parametric O(1) `(==)` subtree sharing, and bridged directly to upstream CompCert `3.18` with zero manual mirrors.

The proof and differential figures below come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (written by [`./rocq/verify.sh`](./rocq/verify.sh)) and [`./diff/diff_report.json`](./diff/diff_report.json) (written by [`./diff/run_diff.sh`](./diff/run_diff.sh)); [`./tests/test_symbolic_locs_verified.py`](./tests/test_symbolic_locs_verified.py) checks the headline figures against both reports.

---

## File Index

| File | Role |
| :--- | :--- |
| [`./rocq/SymLocTypes.v`](./rocq/SymLocTypes.v) | Symbolic expressions (`sym_expr`) and their total order, concrete values and memory (`cmem`), evaluation (`raw_eval`, `eval_addr`), zones and footprints, key validity (`key_valid`), state record and concretization (`gamma_state`), frame theorems |
| [`./rocq/SymLocState.v`](./rocq/SymLocState.v) | The four maps of a state (values, zones, dependencies, syntactic dependencies) with their invariant `wf_state`; `sl_add_key`, `sl_remove_key`, `sl_kill`, `sl_remove_bases`, `sl_prune`; lattice (`sl_join`, `sl_widen`, `sl_narrow`, `sl_is_included`) |
| [`./rocq/SymLocDomain.v`](./rocq/SymLocDomain.v) | Transfer functions: `sl_update`, `sl_assume`, `sl_extract`, `sl_assign`, `sl_logic_assign`, scopes and `free`, recursive `sl_start_call` / `sl_finalize_call`, Mem_exec `sl_filter` / `sl_rebuild` / `sl_reuse`, plus the `_upstream` models of the live defects |
| [`./rocq/SymLocsCexp.v`](./rocq/SymLocsCexp.v) | Stage D hash-consed `_hc` transfer suite, tagged CIL/Eva expression/lval lowering (`lower_cexp_tagged`, `lower_clval_tagged`), sound bit-to-byte floor coarsening (`zone_of_bit_entries`), and canonical state comparison/hashing (`25` theorems) powering the shrunk `verified_symbolic_locs.ml` adapter (`744 -> 392` LoC) |
| [`./rocq/SymLocApi.v`](./rocq/SymLocApi.v) | Non-dependent `SYMBOLIC_LOCS_CORE` API (`126` exported `api_*` values) and `27` API-level theorems |
| [`./rocq/SymLocCompCertBridge.v`](./rocq/SymLocCompCertBridge.v) | Direct bridge to upstream CompCert `3.18` (`Integers`, `Floats`, `Values`, `Memory`, `Ctypes`, `Cop`, `Clight`, `ClightBigstep`) |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | `8` catalogued negative witnesses (`24` theorems: `5` confirmed live bugs, `2` soundness preconditions, `1` candidate) |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for every theorem (`227`/`227`), OCaml extraction directives, extraction of the `34` values Frama-C names (`symbolic_locs_core_rocq`) |
| [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) | The same directives, extraction of the `131` roots the differential harness runs (`symbolic_locs_diff_rocq`) |
| [`./rocq/extracted/symbolic_locs_core_rocq.ml`](./rocq/extracted/symbolic_locs_core_rocq.ml), [`./rocq/extracted/symbolic_locs_core_rocq.mli`](./rocq/extracted/symbolic_locs_core_rocq.mli) | Committed extraction of `Extract.v`, the module Frama-C links (`3,575` and `907` lines) |
| [`./rocq/extracted/symbolic_locs_diff_rocq.ml`](./rocq/extracted/symbolic_locs_diff_rocq.ml), [`./rocq/extracted/symbolic_locs_diff_rocq.mli`](./rocq/extracted/symbolic_locs_diff_rocq.mli) | Committed extraction of `ExtractDiff.v`, the module the differential harness links (`5,138` and `1,327` lines) |
| [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), [`./rocq/float_shim.ml`](./rocq/float_shim.ml), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) | Zarith and float shims, byte-identical to [`../fval-verified/rocq/`](../fval-verified/rocq/zarith_shim.ml) |
| [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json) | Six-gate offline verification and its report |
| [`./diff/c99_symbolic_locs_oracle.c`](./diff/c99_symbolic_locs_oracle.c) | C99 oracle: `26,268` output lines, including `300` memory scenarios executed in real C |
| [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json) | Live differential probe (Parts A to E) and its report |
| [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) | Image `symbolic-locs-rocq:local` (layers before `LABEL` byte-identical to `Engine_core`) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base audit |
| [`../docs/PLAN_SYMBOLIC_LOCS_VERIFIED.md`](../docs/PLAN_SYMBOLIC_LOCS_VERIFIED.md) | Architecture and verification plan (completed) |

There are `9` `.v` files: `7` proof files, `Extract.v` and `ExtractDiff.v`.

---

## Scope: 126 Exported Operations

[`./rocq/SymLocApi.v`](./rocq/SymLocApi.v) exports `126` `api_*` values. [`./rocq/Extract.v`](./rocq/Extract.v) extracts the `34` values that Frama-C names (`dropin-integration/eva_plugins/verified_symbolic_locs/verified_symbolic_locs.ml`: `29` of these operations and the five `SymLocTypes` functions `sym_expr_hash`, `aval_eqb`, `zone_eqb`, `klist_eqb` and `bkt_eqb` that its hash-consing tables call) to `symbolic_locs_core_rocq`; [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) extracts all `126` and the five functions (`131` roots), which the differential harness runs, to `symbolic_locs_diff_rocq` under the same directives. Every definition of `symbolic_locs_core_rocq` appears verbatim in `symbolic_locs_diff_rocq` (gate 4 of `verify.sh`).

| Group | Content |
| :--- | :--- |
| Expressions | `api_ty_{int,float,ptr}`, `api_{econst_int,econst_float,elvar,elmem,eaddrof,eunop,ebinop,ecast}`, `api_{is_lval,expr_ty,expr_is_volatile,sym_expr_cmp,sym_expr_eqb,sym_expr_hash,key_vars}` |
| Concrete semantics | `api_conc_{int,ptr,float,view,eq}`, `api_wrap_int`, `api_eval_{unop,binop,cast}`, `api_mem_{make,write,kill,cell}`, `api_raw_eval`, `api_eval_addr` |
| Abstract values and zones | `api_aval_{int,ints,ptr,join,is_included,bases}`, `api_zone_{bottom,base,range,join,intersects,bases}` |
| State and lattice | `api_{top,empty,find,find_zone,keys,cardinal,deps_of,syn_of,add_key,remove_key,kill,remove_bases,prune,join,widen,narrow,is_included}` |
| Transfer functions | `api_{entry,interesting_exp,update,assume,extract,store_value,store_indeterminate,assign,logic_assign,enter_scope,leave_scope,free,overwrite,start_call,finalize_call,filter,rebuild,reuse}` |
| Upstream models (differential only) | `api_leave_scope_upstream`, `api_free_upstream`, `api_start_call_upstream`, `api_finalize_call_upstream`, `api_reuse_upstream`, `api_widen_upstream` |
| Hash-consed operations, lowering and comparison (`SymLocsCexp`) | `api_hc_default`, `api_{add_key,remove_key,kill,remove_bases,prune,join,widen,is_included,update,assume,store_value,store_indeterminate,assign,assign_lval,logic_assign,logic_assign_dispatch,enter_scope,leave_scope,free,overwrite,start_call,finalize_call,filter,rebuild,reuse}_hc`, `api_lower_{cexp,clval}{,_tagged}`, `api_zone_of_bit_entries`, `api_state_{cmp,eqb,hash}`, `api_values_sorted` |
| Adapter decisions | `api_{join,widen}_fast_hc`, `api_expr_fkind`, `api_extract_opt`, `api_zone_top` |

The `6` `_upstream` values transcribe the upstream code paths, exported so Part E of [`./diff/diff_probe.ml`](./diff/diff_probe.ml) can compare them side by side against the verified operations. They carry no soundness theorem and are formally refuted or characterized in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v).

---

## Semantics and Design Decisions

- **Keys are symbolic expressions.** A key is a `sym_expr` (lvalue `ELVar` / `ELMem`, constants, `EAddrOf`, unary and binary operators, casts) with a decidable total order `sym_expr_cmp`, as `Hcexprs` keys are upstream. Volatile lvalues are never recorded.
- **Concrete side.** A concrete memory `cmem` maps cells `(base, offset)` to bit-level values (`CvalTypes.cval_conc`: integers, binary32 and binary64 bit patterns, pointers) and carries a liveness flag per base. `raw_eval` is the reference evaluation of a key, with wrapping integer arithmetic at the key's width (bit-fields included) and no decision on float equality (`+0.0` and `-0.0` stay distinct values).
- **Abstract side.** A state binds each key to a `CvalTypes.cval` and to the `ModelTypes.zone` its value depends on, and keeps the two inverse maps of upstream (`deps`, `syntactic_deps`). `wf_state` says the inverse maps cover the bindings; `gamma_state s st` says every key evaluates in `st`, inside its abstract value, and keeps doing so as long as its zone is untouched (`key_valid`).
- **Invalidation by zone.** Every write goes through `sl_kill`, which removes the keys whose zone intersects the written zone. A weak update records the written lvalue only when its own address does not depend on the written cells (`precond_assign_self_reference`).
- **Scopes, `free` and recursion remove by base.** `sl_leave_scope`, `sl_free`, `sl_start_call` and `sl_finalize_call` remove every key that mentions a base in its zone or in its value, not only in its syntax. Their soundness is stated against the concrete `cm_kill` and, for recursion, against the concrete renaming `cm_rename`.
- **Mem_exec replay is conservative.** `sl_reuse` replays a cached key only when the key's zone and its value's bases are inside the call's bases and the current input agrees with the cached one on them; it never fails when both states bind a key. It may keep fewer keys than upstream's `reuse`.

---

## What the Theorems Claim (and Do Not Claim)

**Claimed.**

- Well-formedness preservation (`*_wf`) and concretization soundness (`*_sound`) for every verified state and lattice operation (`sl_add_key_sound`, `sl_kill_sound`, `sl_remove_bases_sound`, `sl_prune_sound`, `sl_join_sound_l` / `r`, `sl_widen_sound_l` / `r`, `sl_narrow_sound`, `sl_is_included_sound`).
- Soundness of every transfer function against the concrete memory: `sl_update_sound`, `sl_assume_sound`, `sl_extract_sound`, `sl_assign_value_sound` and `sl_assign_invalidate_sound` (against `cm_write`), `sl_logic_assign_sound`, `sl_enter_scope_sound`, `sl_leave_scope_sound` and `sl_free_sound` (against `cm_kill`), `sl_overwrite_sound`, `sl_start_recursive_call_sound` and `sl_finalize_recursive_call_sound` (against `cm_rename`), `sl_filter_sound`, `sl_rebuild_sound`, `sl_reuse_sound`, and the `27` API-level theorems.
- On the CompCert `3.18` side ([`./rocq/SymLocCompCertBridge.v`](./rocq/SymLocCompCertBridge.v)): a lookup in the abstract state is sound for `Clight.eval_expr` (`bridge_lookup_sound`, `bridge_lookup_evaluates`); `Sset` and `Sassign` are sound, the latter through a `Mem.store` frame (`bridge_sassign_frame`, `bridge_stmt_sassign`); big-step `ClightBigstep.exec_stmt` soundness across `Sskip`, `Sbreak`, `Scontinue`, `Sset`, `Sassign`, `Ssequence`, `Sifthenelse` and `Sloop`; three worked Clight examples (`bridge_example1_constant_propagation`, `bridge_example2_memory_sassign`, `bridge_example3_lookup_after_loop`).

**Not claimed.**

- Nothing is proved directly about Frama-C's OCaml implementation; agreement with live Frama-C is tested differentially.
- No completeness, optimality, or termination/convergence of widening.
- The CompCert bridge covers terminating big-step executions (`ClightBigstep.exec_stmt`) on scalar expressions and does not cover `Scall`, `Sswitch`, `Sgoto`, or `Out_return`. Its determinism and store-frame lemmas follow those of [`../equality-verified/rocq/EqCompCertBridge.v`](../equality-verified/rocq/EqCompCertBridge.v); they are restated here because this stage does not depend on `EqualityVerified`.
- **Axioms.** Abstract values are concretized with `CvalTypes.gamma_cval`, which goes through Flocq and the standard library's real numbers. Every theorem that mentions a concretization therefore inherits the 4 standard `Stdlib.Reals` axioms, in the core files as well as in the bridge. There is no custom axiom.

---

## Summary of Verified Results

| Item | Value |
| :--- | :--- |
| `verify.sh` | 6/6 gates: `source_hygiene`, `clean_build`, `assumption_audit`, `extraction_hygiene`, `ocaml_compile_and_smoke`, `negative_witnesses_and_report` |
| Proved statements | `429`: `227` Theorems + `202` Lemmas, `0` `Admitted`, `0` custom axioms |
| `Print Assumptions` | `227` theorems audited: `95` closed under the global context, `117` with the 4 standard `Stdlib.Reals` axioms only, `15` with those and CompCert's `Events.external_functions_sem` / `Events.inline_assembly_sem` (all `15` in the bridge); `unexpected_axioms: []` |
| Rocq size | `8,527` lines in `9` `.v` files |
| CompCert bridge | `33` theorems + `30` lemmas (`8` closed, `10` Reals-only, `15` with the two `Events` parameters) |
| Negative witnesses | `8` entries, `24` theorems: `5` `bug` (confirmed live), `2` `precond`, `1` `cand` |
| Extraction | `symbolic_locs_core_rocq` (what Frama-C links): the `34` roots of `Extract.v`, `3,575`-line `.ml`, `907`-line `.mli`; `symbolic_locs_diff_rocq` (what the differential harness links): the `131` roots of `ExtractDiff.v` (the `126` `api_*` values and the five `SymLocTypes` functions), `5,138`-line `.ml`, `1,327`-line `.mli`; the same `144` directives, every block of the first module verbatim in the second; no `Obj.magic`, `assert false`, physical equality or mutable reference; byte-identical to committed files |
| Stage D `Hptmap_core` micro-benchmark (`join` + `is_included`, 2,000 iters) | `N=64`: `743.8ms -> 74.3ms` (`10.0x`), `N=256`: `11,085.6ms -> 273.8ms` (`40.5x`), `N=512`: `44,920.0ms -> 542.8ms` (`82.8x`) |
| C99 oracle (Part A) | `26,268` lines, 4-way byte-identical (`gcc`/`clang`, `-O2`/`-O0`) and ASan/UBSan clean |
| Live reproducers (Part B) | `5` programs, each reproduced with `-eva-domains symbolic-locations` and sound with the cvalue-only control; the two Mem_exec defects are sound with `-eva-no-memexec` |
| Seeded C99 snippets (Part C) | `60` snippets, four compilers and ASan/UBSan per snippet, `180` Frama-C runs (domain, domain without Mem_exec, cvalue control): `0` unsound, `0` timeouts |
| Direct OCaml `Eva__Symbolic_locs.D` (Part D) | `10` lattice laws on `top` and `empty`, the only states the installed interface can build |
| Extracted `Symbolic_locs_diff_rocq` (Part E) | `4,800` width conversions, `14,348` binary and `1,500` unary operations, `214` float bit patterns, `300` memory scenarios (`5,400` steps, `1,872` reads equal to C, `3,990` key checks), `0` failures; a no-kill mutant is caught; all `5` defects reproduced by the `_upstream` models and absent from the verified functions |

---

## Frama-C `34.0~beta` Findings

Per Section 1 of [`../AGENTS.md`](../AGENTS.md), no upstream bug report is created in this repository. The five confirmed live defects below are tracked as GitHub issues of this repository for later packaging in the `frama-c` repository.

### Confirmed live defects (5)

All five are reproduced deterministically by [`./diff/run_diff.sh`](./diff/run_diff.sh) on live Frama-C `34.0~beta`, formally refuted in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v), absent from the verified operations, and reproduced by the `_upstream` models in Part E. Each reproducer is executed with `gcc -O0` and `clang -O2`, which agree, and is ASan/UBSan clean.

1. **Mem_exec replay re-injects a stale key (`bug_memexec_stale_reuse`; `symbolic_locs.ml:407-414,583-605`; [issue 57](https://github.com/Harvester57/Frama-C-verification/issues/57)).**
   - Diff report ID: `live_memexec_stale_reuse` (`repro_memexec_stale_reuse.c`).
   - Impact: soundness. The cached output of a call keeps a key (`t[i] -> {&x}`) whose own zone is outside what the call reads or writes; the replay puts it back after `t` has been overwritten. Under default `-eva -eva-domains symbolic-locations`, `main` becomes `NON TERMINATING` with `0` alarms although the program prints `ok=1`. Sound with `-eva-no-memexec` and with the cvalue control.
   - Witnesses: `refute_memexec_stale_reuse`, `fixed_memexec_stale_reuse_satisfies_spec`.
2. **Mem_exec replay aborts when both states bind a key (`bug_memexec_merge_crash`; `symbolic_locs.ml:59-63,425-432`; [issue 58](https://github.com/Harvester57/Frama-C-verification/issues/58)).**
   - Diff report ID: `live_memexec_merge_crash` (`repro_memexec_merge_crash.c`).
   - Impact: crash. `K2V.merge` uses `decide = assert false`; the analysis stops with `Assertion failed` at `symbolic_locs.ml`, line 62 (exit code 125). Sound with `-eva-no-memexec` and with the cvalue control.
   - Witnesses: `refute_memexec_merge_crash`, `fixed_memexec_merge_crash_satisfies_spec`.
3. **`free` keeps keys whose value points into the freed base (`bug_free_dangling`; `symbolic_locs.ml:215-220`; [issue 59](https://github.com/Harvester57/Frama-C-verification/issues/59)).**
   - Diff report ID: `live_free_dangling` (`repro_free_dangling.c`).
   - Impact: soundness. The stale key answers a read of a possibly dangling pointer and masks the `!\dangling(&t[i])` alarm that the cvalue control emits.
   - Witnesses: `refute_free_dangling`, `fixed_free_dangling_satisfies_spec`.
4. **`finalize_call` ignores recursion (`bug_recursive_finalize_stale`; `symbolic_locs.ml:547`; [issue 60](https://github.com/Harvester57/Frama-C-verification/issues/60)).**
   - Diff report ID: `live_recursive_finalize_stale` (`repro_recursive_finalize_stale.c`, `-eva-unroll-recursive-calls 2`).
   - Impact: soundness. A key created by the inner instance over the caller's locals survives the return and contradicts the caller's later writes; the end of the program is lost with `0` alarms although it prints `res=9`.
   - Witnesses: `refute_recursive_finalize_stale`, `fixed_recursive_finalize_stale_satisfies_spec`.
5. **`start_recursive_call` removes keys by syntax only (`bug_recursive_start_stale`; `symbolic_locs.ml:343-349,538-545`; [issue 61](https://github.com/Harvester57/Frama-C-verification/issues/61)).**
   - Diff report ID: `live_recursive_start_stale` (`repro_recursive_start_stale.c`, `-eva-unroll-recursive-calls 2`).
   - Impact: soundness. A key `*p` whose zone covers the caller's locals survives the start of the recursive call and goes stale when the inner instance writes them through an alias; the true assertion `res == 7` gets status invalid.
   - Witnesses: `refute_recursive_start_stale`, `fixed_recursive_start_stale_satisfies_spec`.

### Documented preconditions (2, not live defects)

- **`precond_leave_scope_syntactic`** (`symbolic_locs.ml:343-349,455-457`): upstream `leave_scope` removes the keys that mention a leaving variable in their syntax or value, not those whose zone covers it. No wrong result was obtained on live Frama-C, because the pointer of such a key becomes an escaping address that the cvalue domain evaluates first. The unconditional specification is refuted (`refute_leave_scope_syntactic`); the verified `sl_leave_scope` removes by base (`fixed_leave_scope_syntactic_satisfies_spec`).
- **`precond_assign_self_reference`** (`symbolic_locs.ml:357-372`): a weak update must not record an lvalue whose address depends on the written cells; upstream and the verified `sl_store_value` both guard it (`refute_assign_self_reference` refutes the unguarded variant, `fixed_assign_self_reference_satisfies_spec`).

### Candidate (1, not confirmed live)

- **`cand_widen_orphan_zone`** (`symbolic_locs.ml:311-314`): upstream `widen` can keep the zone of a key whose value it drops, which breaks the internal invariant between the two maps (`companion_widen_orphan_zone_upstream`). No wrong analysis result was obtained from it on live Frama-C; the verified `sl_widen` keeps the maps aligned (`sl_widen_wf`).

---

## Reproducible Commands (Windows PowerShell)

Run from the repository root. No `-v` bind mount is used ([`../AGENTS.md`](../AGENTS.md), Section 2).

```powershell
# 1. Build the proof image (one time)
docker build -f symbolic-locs-verified/docker/Dockerfile.rocq -t symbolic-locs-rocq:local symbolic-locs-verified

# 2. Replay the proofs offline: stage the domain next to its five sibling theories
$stage = Join-Path $env:TEMP "symbolic-locs-stage"
Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
New-Item -ItemType Directory -Force $stage | Out-Null
Copy-Item -Recurse symbolic-locs-verified (Join-Path $stage "symbolic-locs-verified")
foreach ($d in "ival-verified", "fval-verified", "offsetmap-verified", "cvalue-verified", "model-verified") {
  New-Item -ItemType Directory -Force (Join-Path $stage $d) | Out-Null
  Copy-Item -Recurse (Join-Path $d "rocq") (Join-Path $stage "$d/rocq")
}
$cid = docker create --network=none --entrypoint bash symbolic-locs-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/symbolic-locs-verified/rocq && bash verify.sh"
try {
  docker cp "$stage/." "${cid}:/tmp/src"
  docker start -a $cid
  docker cp "${cid}:/tmp/work/symbolic-locs-verified/rocq/rocq_report.json" symbolic-locs-verified/rocq/rocq_report.json
} finally {
  docker rm -f $cid | Out-Null
}

# 3. Live differential probe against Frama-C 34.0~beta
$cid = docker create --network=none --entrypoint bash framac-analysis:latest -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/diff && bash run_diff.sh"
try {
  docker cp "symbolic-locs-verified/." "${cid}:/tmp/src"
  docker start -a $cid
  docker cp "${cid}:/tmp/work/diff/diff_report.json" symbolic-locs-verified/diff/diff_report.json
} finally {
  docker rm -f $cid | Out-Null
}

# 4. Host tests and linters (the root pyproject.toml does not list this stage: name the path)
$env:PYTHONIOENCODING="utf-8"
python -m pytest symbolic-locs-verified/tests -n auto
python -m ruff check symbolic-locs-verified/tests
python -m ruff format --check symbolic-locs-verified/tests
python -m mypy symbolic-locs-verified/tests

# 5. Offline proof replay and live differential probe through the test suite
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest symbolic-locs-verified/tests -n 2
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

---

## Limitations

- The model is standalone: it is not wired into Frama-C's Eva plugin, and its correspondence with upstream OCaml is checked by differential testing rather than verified compilation of Frama-C itself.
- The installed `Eva__Symbolic_locs` exposes only `D` and `registered`: no state other than `top` and `empty` can be built without running an analysis, so Part D checks lattice laws on those two states only. The domain's behaviour on real states is exercised through whole-program runs (Parts B and C).
- Part C found no unsound result on its `60` generated snippets; the five defects come from the targeted hunt, not from the generator.
- The CompCert bridge covers terminating big-step Clight executions on scalar values and does not cover `Scall`, `Sswitch`, `Sgoto`, or `Out_return`.
- The root `pyproject.toml` and the root `README.md` are left untouched by this stage; the test path has to be named explicitly.
- The trusted computing base is audited in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).
