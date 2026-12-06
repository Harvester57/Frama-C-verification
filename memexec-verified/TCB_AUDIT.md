# Trusted Computing Base Audit: `MemExec_core`

This audit states what has to be trusted for the claims of [`./README.md`](./README.md) and what was checked mechanically. Figures come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

---

## 1. Rocq Proof and Axiom Boundary

### 1.1 Toolchain

Rocq `9.2.0` (the report records "The Rocq Prover, version 9.2"), Flocq `4.2.2`, upstream `coq-compcert.3.18`, OCaml `5.5.2`, Zarith `1.14`, all pinned in [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq). The layers of that file before `LABEL` are byte-identical to those of the `Engine_core` image (checked by the test suite). The build runs offline (`docker create --network=none`).

### 1.2 Gates of `verify.sh`

[`./rocq/verify.sh`](./rocq/verify.sh) passes 6/6 gates:

1. `source_hygiene`: no `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context` or `Abort` in the comment-stripped `.v` files; ASCII, LF, no tab; no solver cache; shim parity.
2. `clean_build`: `dune build` of the five sibling theories (`IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`) and of `MemExecVerified` from scratch (`27.894s`).
3. `assumption_audit`: every theorem is under `Print Assumptions` in [`./rocq/Extract.v`](./rocq/Extract.v) and falls in one of the three allowed classes.
4. `extraction_hygiene`: no `Obj.magic`, `assert false`, physical equality (`==`), mutable reference (`ref`/`:=`/`mutable`), or float primitive in the extracted code; the fresh extraction is byte-identical to the committed files.
5. `ocaml_compile_and_smoke`: the extraction compiles against [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), its `MEMEXEC_CORE` signature is checked (`35` values: `34` `api_*` operations + `memexec_exported_ops`), and a smoke test exercises verified operations and all three upstream bug models.
6. `negative_witnesses_and_report`: the `WITNESS` catalogue of [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) is checked against the theorem names and against [`./diff/diff_report.json`](./diff/diff_report.json) (every entry of class `bug` must be confirmed live in the diff report), and [`./rocq/rocq_report.json`](./rocq/rocq_report.json) is written.

### 1.3 Files

| File | Lines | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [`./rocq/MemExecContract.v`](./rocq/MemExecContract.v) | 513 | 8 | 13 | Abstract domain MemExec contract, frame separation, and `Domain_product` preservation |
| [`./rocq/MemExecCache.v`](./rocq/MemExecCache.v) | 821 | 11 | 9 | `diff_base_full_zone`, bounded `expand_inputs` fixpoint, partition key preservation, `store_computed_call`, replay soundness |
| [`./rocq/InoutRecursion.v`](./rocq/InoutRecursion.v) | 658 | 19 | 6 | `Inout_access` lattice/over-approximation, call dispatch, `rec_make` / `rec_revert`, pointer-aliased unrolling |
| [`./rocq/MemExecApi.v`](./rocq/MemExecApi.v) | 744 | 11 | 10 | Exported non-dependent `MEMEXEC_CORE` API (`34` `api_*` operations + `memexec_exported_ops`), concrete instances, fixed/upstream recursion & memexec handlers |
| [`./rocq/MemExecCompCertBridge.v`](./rocq/MemExecCompCertBridge.v) | 650 | 14 | 7 | Direct CompCert `3.18` `Clight` / `ClightBigstep` bridge |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 213 | 13 | 0 | `6` catalogued negative witnesses (`3` live bugs `#32`/`#33`/`#34`, `3` formal contract design traps) |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 300 | 0 | 0 | Assumption audit (`76`/`76`) and OCaml extraction directives |

Total: `3,899` lines, `76` Theorems, `45` Lemmas, `121` proved statements, `0` `Admitted`.

### 1.4 Axiom Partition

All `76` theorems are audited; `unexpected_axioms` is empty.

| Class | Count | Where |
| :--- | ---: | :--- |
| Closed under the global context | `62` | Every theorem of `MemExecContract.v` (`8`), `MemExecCache.v` (`11`), `InoutRecursion.v` (`19`), `MemExecApi.v` (`11`), `NegativeWitnesses.v` (`13`) |
| The 4 standard `Stdlib.Reals` axioms only | `10` | Bridge theorems over `Mem.load` / `Mem.store`, `mem_agree_on`, `patch_mem_blocks_exists`, `eval_expr` / `eval_lvalue` (`MemExecCompCertBridge.v`) |
| Those 4 axioms plus CompCert's two `Events` parameters | `4` | Bridge theorems over `ClightBigstep.eval_funcall` and `bigstep_program_terminates` (`eval_funcall_sassign_frame_separated`, `clight_memexec_eval_funcall_sound`, `clight_worked_cached_call_sound`, `clight_worked_program_terminates_sound`) |

The 4 axioms are `ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic`, and `FunctionalExtensionality.functional_extensionality_dep`. Upstream CompCert's `Floats`, `Cop`, and `Clight.eval_expr` depend on them; the core domain itself (`MemExecContract`, `MemExecCache`, `InoutRecursion`, `MemExecApi`, `NegativeWitnesses`) is 100% closed under the global context. The two parameters are `Events.external_functions_sem` and `Events.inline_assembly_sem`, declared by CompCert itself; no axiom or parameter is declared in `memexec-verified/`.

### 1.5 CompCert Bridge

`14` theorems and `7` lemmas over `compcert.lib.{Coqlib,Maps,Integers}`, `compcert.common.{AST,Values,Memdata,Memory,Globalenvs,Events}`, and `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`, imported directly with zero manual CompCert mirrors (checked by the test suite). What has to be trusted is the modelling scope stated in [`./rocq/MemExecCompCertBridge.v`](./rocq/MemExecCompCertBridge.v): terminating `ClightBigstep.eval_funcall` / `bigstep_program_terminates` semantics over `Sassign` bodies and scalar global blocks with matching `Mem.valid_pointer` support across the read footprint.

### 1.6 Negative Witnesses

`6` entries and `13` closed theorems. The class of an entry is one field of a `WITNESS` line read by [`./rocq/verify.sh`](./rocq/verify.sh):

| Class | Entries |
| :--- | :--- |
| `bug` (confirmed live on Frama-C `34.0~beta`, Issues `#32`, `#33`, `#34`) | `bug_octagons_recursive_finalize_modified` (`live_oct_rec_finalize`), `bug_taint_recursive_unscope_drops_caller_taint` (`live_taint_rec_unscope`), `bug_taint_memexec_acsl_taint_dropped` (`live_taint_memexec_acsl`) |
| `design` (formal contract soundness traps) | `design_omitting_relate_closure`, `design_omitting_output_invalidation_reuse`, `design_dropping_caller_frame_ptr_writes` |

A refutation applies to the faithful upstream transcription in the Rocq model (`api_rec_finalize_oct_upstream`, `api_rec_finalize_taint_upstream`, `api_taint_memexec_store_upstream`, and the buggy models in `NegativeWitnesses.v`). Fidelity to live Frama-C `34.0~beta` is established for all three `bug` entries by deterministic live reproducers in [`./diff/run_diff.sh`](./diff/run_diff.sh).

---

## 2. OCaml Extraction and Shim Audit

### 2.1 Extraction

[`./rocq/Extract.v`](./rocq/Extract.v) extracts the `34` `api_*` operations plus `memexec_exported_ops` from `MemExecApi` to [`./rocq/extracted/memexec_core_rocq.ml`](./rocq/extracted/memexec_core_rocq.ml) (`1,309` lines) and [`./rocq/extracted/memexec_core_rocq.mli`](./rocq/extracted/memexec_core_rocq.mli) (`474` lines). Gate 4 and [`./tests/test_memexec_verified.py`](./tests/test_memexec_verified.py) verify zero `Obj.magic`, zero `assert false`, zero physical equality (`==`), zero mutable state (`ref`, `:=`, `mutable`), zero float primitives, and byte-identity with a fresh build.

### 2.2 Shim

[`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` lines) is byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) (SHA-256 `63301c0e6b33dad6d5ba0b0c0f601241c148974d67da82d17500d6c9a1d18724`, checked by `verify.sh` and the test suite). The extracted code references `11` names of `Zarith_shim`: `z`, `z_2p`, `z_2p1`, `z_add`, `z_eqb`, `z_leb`, `z_ltb`, `z_max`, `z_min`, `z_one`, `z_zero`. No runtime stdlib/imperative modules (`Obj`, `Unix`, `Sys`, `Marshal`, `Printf`, `Format`, `Hashtbl`, `Array`, `Bytes`, `Q`) appear in [`./rocq/extracted/memexec_core_rocq.ml`](./rocq/extracted/memexec_core_rocq.ml).

### 2.3 Extraction Realizations

- `Z`, `positive`, and `N` map to Zarith integers through `Zarith_shim`; `nat` maps to OCaml `int`; `comparison` maps to OCaml `int` (`0`, `-1`, `1`). Exactness of `nat`-to-`int` below `Sys.max_int` is a standard extraction TCB assumption.
- `Extract.v` also contains pruning stubs for unreachable `Pos` / `Z` helpers (`sub_mask`, `sub_mask_carry`, `sqrtrem`, `sqrtrem_step`, `succ_double_mask`, `double_mask`, `double_pred_mask`, `Pos.iter`, `Z.to_pos`). None of those stub bodies appear in the extracted `.ml`.

### 2.4 Trusted

The Rocq kernel and extractor, Flocq and upstream CompCert `3.18` definitions, `ocamlopt`, Zarith and GMP, and [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml).

### 2.5 Not in the Proof TCB

[`./tests/test_memexec_verified.py`](./tests/test_memexec_verified.py), [`./rocq/verify.sh`](./rocq/verify.sh), [`./diff/diff_probe.ml`](./diff/diff_probe.ml), and [`./diff/c99_memexec_oracle.c`](./diff/c99_memexec_oracle.c) are validation tools: a defect in them could hide a bug but cannot invalidate a Rocq proof.

---

## 3. C99 Oracle and Differential Probe Audit

### 3.1 Oracle

[`./diff/c99_memexec_oracle.c`](./diff/c99_memexec_oracle.c) (`950` lines) holds `42` UB-free C99 programs exercising interprocedural call caching, pointer writes across calls, recursion up to mutual and pointer-aliased cases, dynamic/weak bases, and cross-domain coupling. `run_diff.sh` compiles with `gcc` and `clang` at `-O2` and `-O0` under `-std=c99 -Wall -Wextra -Werror`, checks four-way byte-identical output (`304` lines, `346` parsed records), and runs `clang -fsanitize=address,undefined` cleanly. Recursive helpers carry ACSL `assigns` annotations (`/*@ assigns ... */`, ignored by C compilers as comments) so Frama-C does not emit spurious `assigns:missing` stops at depth `0` or `1`.

### 3.2 Probe

[`./diff/diff_probe.ml`](./diff/diff_probe.ml) (`1,040` lines, unverified OCaml) drives `13` live Frama-C `34.0~beta` oracle runs (`memexec`, `nomemexec`, `unroll{0,1,2}`, `octagon`, `oct_calls`, `equality`, `symloc`, `bitwise`, `gauges`, `taint`, `traces`), `100` seeded C99 snippets (`244` concrete 4-way records, `0` dropped by ASan/UBSan) across `4` Eva configurations (`snip_memexec`, `snip_nomemexec`, `snip_oct`, `snip_eq`), direct checks on extracted `Memexec_core_rocq` (`2,127` checks, `0` failures), and live reproduction of Issues `#32`, `#33`, and `#34`. Note that `oracle_equality` (`192` checks vs `228` in other runs) and `snip_eq` (`184` checks vs `229` in other snippet runs) exclude recursive test cases affected by already-tracked Issue `#22` (`Equality_core` bottom on recursive calls).

### 3.3 What the Probe Does Not Establish

- The differential campaign is finite and seeded (`seed 42`).
- Per [`../AGENTS.md`](../AGENTS.md) Section 1, no upstream bug report file is created in this repository; Issues `#32`, `#33`, and `#34` track the three newly confirmed Frama-C defects on `Harvester57/Frama-C-verification`.
