# Trusted Computing Base Audit: `Multidim_core`

This audit states what has to be trusted for the claims of [`./README.md`](./README.md) and what was checked mechanically. Figures come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

---

## 1. Rocq Proof and Axiom Boundary

### 1.1 Toolchain

Rocq `9.2.0` (the report records "The Rocq Prover, version 9.2"), Flocq `4.2.2`, upstream `coq-compcert.3.18`, OCaml `5.5.2`, Zarith `1.14`, all pinned in [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq). The layers of that file before `LABEL` are byte-identical to those of the `Gauges_core` image (checked by the test suite). The build runs offline (`docker create --network=none`).

### 1.2 Gates of `verify.sh`

[`./rocq/verify.sh`](./rocq/verify.sh) passes 6/6 gates:

1. `source_hygiene`: no `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context` or `Abort` in the comment-stripped `.v` files; encoding; no solver cache; shim parity.
2. `clean_build`: `dune build` of the five sibling theories and of `MultidimVerified` from scratch (about `32` seconds on the development machine; the multidim theory emits one warning).
3. `assumption_audit`: every theorem is under `Print Assumptions` in `Extract.v` and falls in one of the three allowed classes.
4. `extraction_hygiene`: no `Obj.magic`, `assert false`, physical equality, mutable reference or float primitive in the extracted code; the extraction is identical to the committed files.
5. `ocaml_compile_and_smoke`: the extraction compiles against the shim, its signature is checked and a smoke test runs.
6. `negative_witnesses_and_report`: the `WITNESS` lines of `NegativeWitnesses.v` are checked against the theorem names and against the diff report, and the report is written. An entry of class `bug` that the diff report lists as rejected or as not reproduced live fails the gate; an identifier that the diff report does not have, or a known bug without a line, is recorded in `notes` (the shipped report has `notes: []`, and the test suite requires it).

### 1.3 Files

| File | Lines | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [`./rocq/MultidimTypes.v`](./rocq/MultidimTypes.v) | 1,123 | 0 | 46 | Types, concretization, shared lemmas |
| [`./rocq/AbstractOffset.v`](./rocq/AbstractOffset.v) | 936 | 11 | 12 | Abstract offsets |
| [`./rocq/Segmentation.v`](./rocq/Segmentation.v) | 2,419 | 16 | 82 | Bounds and segmentations |
| [`./rocq/AbstractStructure.v`](./rocq/AbstractStructure.v) | 713 | 19 | 17 | Structures and disjunctions |
| [`./rocq/TypedMemory.v`](./rocq/TypedMemory.v) | 1,580 | 21 | 43 | Typed memories |
| [`./rocq/MultidimApi.v`](./rocq/MultidimApi.v) | 123 | 0 | 0 | Exported API |
| [`./rocq/MultidimCompCertBridge.v`](./rocq/MultidimCompCertBridge.v) | 1,727 | 29 | 63 | CompCert bridge |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 690 | 28 | 4 | Negative witnesses, with the reduced models of the glue |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 363 | 0 | 0 | Assumption audit and extraction |

Total: `9,674` lines, `124` Theorems, `267` Lemmas, `391` proved statements, `0` `Admitted`.

The comment at the head of `Extract.v` gives the same counts per file and the total of `124` (the report and the test suite count the directives, not the comment).

### 1.4 Axiom partition

All `124` theorems are audited; `unexpected_axioms` is empty.

| Class | Count | Where |
| :--- | ---: | :--- |
| Closed under the global context | `95` | Every theorem of `AbstractOffset.v`, `Segmentation.v`, `AbstractStructure.v`, `TypedMemory.v` and `NegativeWitnesses.v` |
| The 4 standard `Stdlib` axioms only | `24` | Bridge theorems over `Mem.load`, `Mem.store` and the layout of a tree (`bridge_load_*`, `bridge_store_*`, `bridge_load_store_path`, `bridge_union_int_read`, `bridge_*_in_gamma`, `bridge_array_cell_scalar`, `bridge_array_cell_raw`, `bridge_*_itv`, `bridge_tagged_struct_update`, `bridge_init_inv_gamma`) |
| Those 4 axioms plus CompCert's two `Events` parameters | `5` | Bridge theorems stated over `ClightBigstep.exec_stmt` (`bridge_init_iteration`, `bridge_init_loop_sound`, `bridge_init_for_sound`, `bridge_init_for_exec`, `bridge_tagged_update_exec`) |

The 4 axioms are `ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic` and `FunctionalExtensionality.functional_extensionality_dep`. They enter through the CompCert libraries that the bridge imports; the model is integer-only and declares no real-valued definition of its own. The two parameters are `Events.external_functions_sem` and `Events.inline_assembly_sem`, declared by CompCert itself; the bridge uses no property of them. No axiom is declared in this directory. No bridge theorem is closed under the global context.

### 1.5 CompCert bridge

`29` theorems and `63` lemmas over `compcert.lib.Integers`, `compcert.common.{Values,Memory,Memdata,Globalenvs,Events}` and `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`, imported directly (no manual mirror; checked by the test suite). What has to be trusted here is the modelling choice, stated in the header of [`./rocq/MultidimCompCertBridge.v`](./rocq/MultidimCompCertBridge.v): a tree is decoded from a block at a C type built from `Tint I32 Signed`, `Tarray`, `Tstruct` and `Tunion`; a leaf is what `Mem.load Mint32` returns; cells of a tree outside the object are not constrained by the memory; only members laid out as `Full` (no bit-field) are related to the memory; for a union, the theorems cover the active member, plus the reading of an `int` member when the active one is an `int` too; the installed CompCert is the x86-64 port. The theorems about statements are big-step and concern two programs: an initialization loop and a tagged-structure update.

### 1.6 Negative witnesses and live defects

11 `WITNESS` entries and `28` closed theorems. There is no other kind of line: every one of the ten live defects has a `WITNESS` line of class `bug` and a closed refutation theorem. The class of an entry is one field of its `WITNESS` line, read by `verify.sh`:

| Line | Entries |
| :--- | :--- |
| `WITNESS`, class `bug`, stated on the types and operations of `Multidim_core` (5; `inside_modelled_core: true` in the diff report) | `raw_union_padding` (`bug_multidim_union_padding`), `bound_unsigned_wrap` (`bug_multidim_unsigned_wrap_bound`), `incr_unsigned_wrap` (`bug_multidim_unsigned_wrap_incr`), `add_index_out_of_range` (`bug_multidim_pointer_index_range`), `empty_segmentation` (`bug_multidim_partition_empty_crash`, category `crash`) |
| `WITNESS`, class `bug`, stated on a reduced model of the unmodelled glue (5; `inside_modelled_core: false`) | `copy_loses_referers` (`bug_multidim_copy_loses_referers`), `scope_drops_referers` (`bug_multidim_scope_drops_referers`), `memexec_stale_bounds` (`bug_multidim_memexec_stale_bounds`), `linearity_addrof` (`bug_multidim_linearity_addrof`), `oracle_addrof_crash` (`bug_multidim_oracle_addrof_crash`, category `crash`) |
| `WITNESS`, class `design` (model level only, on `Multidim_core`) | `design_weak_erase_array_bounds` |

Four points have to be read with care:

- **A refutation is a statement about a transcription.** For the six entries on `Multidim_core`, `refute_*` theorems are about the transcription of the upstream code in the model (`raw_upstream`, `guard_upstream`, `add_index_upstream`, `check_upstream`, `we_keep_bounds`), each proved on one concrete instance. That the transcription is faithful is trusted, supported for the five `bug` entries by the live reproduction.
- **The reduced models of the glue are an assumption.** `Multidim_core` has no model of `cell_memory.ml` and `cell_oracle.ml`, and its bounds cannot hold a C expression. The theorems of the five other `bug` entries are about reduced models that `NegativeWitnesses.v` defines itself, written from the cited upstream lines: a table of referers (`rstate`, with the invariant `ref_inv` and the assignment `assign_refs`; operations `copy_upstream`, `scope_upstream`, `assign_replay`) for `copy_loses_referers`, `scope_drops_referers` and `memexec_stale_bounds`, and a small expression type (`bexp`, with `linearity_upstream`, `accept_upstream` and `oracle_upstream`) for `linearity_addrof` and `oracle_addrof_crash`. They state the mechanism of each defect on one concrete instance. That these reduced models are faithful to `cell_memory.ml` and `cell_oracle.ml` (and to `Bound.linearity` of `segmentation.ml`) is trusted and not checked by any gate. The reduced models reuse the bounds of the model (`mbound`, `mb_incr`, `mb_vars`, `eval_bound`, `env_incr`) and its oracle type, but nothing relates them to the upstream glue code or to the memories of `Multidim_core`, they are not extracted, and no test exercises them. The live evidence for these five defects is the replay of the probe on the reproducers, not the theorems. The diff report still says `inside_modelled_core: false` for them, which is correct: the modelled core is `Multidim_core`.
- **No fixed counterpart outside `Multidim_core` is extracted.** `fixed_bound_unsigned_wrap_satisfies_spec` and `fixed_incr_unsigned_wrap_satisfies_spec` are about `guard_no_wrap`, and `fixed_add_index_out_of_range_satisfies_spec` is about `add_index_checked`. Both are defined in `NegativeWitnesses.v` only. The exported `api_ao_add_index` is the unchecked operation, and a bound of the extracted model is the mathematical `x + c`. For these three defects the diff report records `multidim_core_sound: null`: the guard is a hypothesis that the caller of the extracted code establishes. The fixed counterparts of the five reduced-model entries (`copy_fixed`, `scope_fixed`, `assign_refs`, `linearity_fixed`, `oracle_fixed`) are reduced models too: they are not extracted and are not a repair of any code.
- **The glue itself stays unverified.** `cell_memory.ml`, `cell_location.ml`, `cell_oracle.ml` and `multidim.ml` are not modelled; the reduced models cover only the mechanism of five defects.

---

## 2. OCaml Extraction and Shim Audit

### 2.1 Extraction

[`./rocq/Extract.v`](./rocq/Extract.v) extracts exactly the 63 `MultidimApi.api_*` values to [`./rocq/extracted/multidim_core_rocq.ml`](./rocq/extracted/multidim_core_rocq.ml) (`3,510` lines) and its `.mli` (`959` lines). Gate 4 and the test suite check the hygiene properties and that a fresh extraction is identical to the committed one.

### 2.2 Shim

[`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` lines) is byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) (checked by `verify.sh` and by the test suite). The extracted code references 20 names of it: the type `z` and the values `z_zero`, `z_one`, `z_2p`, `z_add`, `z_sub`, `z_mul`, `z_opp`, `z_abs`, `z_min`, `z_max`, `z_eqb`, `z_leb`, `z_ltb`, `z_geb`, `z_gtb`, `z_fdiv`, `z_fmod`, `z_gcd`, `z_lcm`. There is no float shim and no C stub. The only direct standard-library reference of the extracted code is `Stdlib.succ`.

### 2.3 Extraction realizations

- `Z`, `positive` and `N` are realized by Zarith integers through the shim; `nat` is realized by OCaml `int` (`0`, `Stdlib.succ`). The `nat`-to-`int` realization is exact only below `max_int`; no proof bounds the `nat` values of the model (the fuels and the segment limit), which is a trusted point of the extraction.
- `Extract.v` also carries inexact pruning stubs for standard-library functions that the 63 operations do not reach (for example `Pos.sub_mask`, `Pos.size`, `Pos.size_nat`, `Pos.iter`, `Z.to_pos`). They exist to keep unused code out of the extraction. The test suite checks that none of the stub bodies occurs in the extracted `.ml`. A stub that became reachable would have to be replaced by an exact realization.

### 2.4 Trusted

The Rocq kernel and extractor, Flocq and CompCert definitions, `ocamlopt`, Zarith and GMP, and the shim.

For what the theorems mean with respect to Frama-C, two more things are trusted and not proved: that the model is a faithful transcription of the four modelled upstream files, and that the reduced models of Section 1.6 (the table of referers and the expression type of `NegativeWitnesses.v`) are faithful to `cell_memory.ml`, `cell_oracle.ml` and `Bound.linearity`. An error in either cannot make a Rocq theorem false, but it would make the theorem say nothing about the upstream code.

### 2.5 Not in the proof TCB

The Python test suite, `verify.sh` as a script, the differential probe and the C99 oracle are checking tools: an error in them can hide a problem but cannot make a Rocq theorem false.

---

## 3. C99 Oracle and Differential Probe Audit

### 3.1 Oracle

[`./diff/c99_multidim_oracle.c`](./diff/c99_multidim_oracle.c) holds `153` programs and produces `22,559` records. `run_diff.sh` builds it with `gcc` and `clang` at `-O2` and `-O0` under `-std=c99 -Wall -Wextra -Werror`, compares the four outputs byte for byte, and runs one `clang -fsanitize=address,undefined` build that must be clean and print the same output. (The header of the oracle says that the file runs clean under the sanitizers "with both compilers"; `run_diff.sh` replays the sanitizer run with `clang` only.) The oracle is hand-written and unverified; its contract (program markers, `TYPES` blocks, snapshot statements, deterministic input enumeration, self-checks) is in its header and checked syntactically by the test suite. Freedom from undefined behaviour of the oracle programs is by construction, by four-way agreement and by the sanitizer run, not proved. The results depend on implementation properties listed in the header (two's complement, little-endian x86-64 layout for the union and byte-view programs).

### 3.2 Probe

[`./diff/diff_probe.ml`](./diff/diff_probe.ml) (unverified OCaml) drives Frama-C `34.0~beta`:

- Part B checks that every concrete record lies in what Eva prints with the multidim domain, in 10 option sets, and runs 4 controls without the domain. The upstream domain fails `779` checks that no control run fails, in 3 oracle programs.
- Part D calls the extracted operations directly on `600` generated cases and checks each step with an executable transcription of the concretization. That transcription is unverified OCaml, and covers trees without union.
- Part E registers the extracted code as the Eva domain `multidim-core` and runs `110,280` checks, with `0` soundness failures and `0` crashes.
- The catalogue replays the ten live defects on the reproducers of [`./diff/live/`](./diff/live/), with the upstream domain, without it, and with `multidim-core`.

**The glue of Part E is trusted testing code.** It plays the part of `cell_memory.ml`, `cell_location.ml` and `Bound.of_exp`: it converts Eva values, expressions and locations to the model; it makes a symbolic bound only under a no-wrap guard of its own; it shifts or forgets the bounds at an assignment; it has no referer sets and visits every memory; it locates pointer accesses with `api_ao_of_ival` and never calls `api_ao_add_index`; it makes updates strong only for one base and a singleton offset. A wrong conversion could hide or create a failure. This glue is where the hypotheses of the theorems are established, and none of it is verified. Part E is therefore evidence about the extracted operations as driven by this glue on these programs, not a proof about an integration into Eva. In particular, the clean runs of `multidim-core` on the reproducers of the five defects outside the modelled core show properties of the glue, not verified repairs.

### 3.3 What the probe does not establish

- The run is seeded (`42`, `600` direct-call cases) and finite. There is no generated-snippet part.
- The attribution of the `779` live failures to `bug_multidim_unsigned_wrap_bound` and `bug_multidim_unsigned_wrap_incr` is checked by the probe only in part (the program text has the trigger, and the program does not fail with `multidim-core`); beyond that it rests on manual counterfactual runs that `run_diff.sh` does not replay.
- The rejection of the 7 candidates rests on manual container runs that are not replayed.
- That the fuel computed by `tm_join`, `tm_widen`, `tm_is_included` and `tm_incr_bound` is always enough is not proved. Fuel exhaustion was not measured (the diff report has no counter of exhausted fuels); it only costs precision, since the fallback is sound.
- The option tested for the segment limit is `-eva-multidim-segment-limit` (3, 4, 16 and the default); the option `-eva-multidim-slice-limit` named in the specification of this work does not exist in `34.0~beta`.
- Per [`../AGENTS.md`](../AGENTS.md), no upstream report is created in this repository.
