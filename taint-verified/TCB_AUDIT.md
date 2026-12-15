# Trusted Computing Base Audit: `Taint_core`

This audit states what must be trusted for the soundness claims in [`./README.md`](./README.md) and what is checked mechanically by [`./rocq/verify.sh`](./rocq/verify.sh), [`./diff/run_diff.sh`](./diff/run_diff.sh), and [`./tests/test_taint_verified.py`](./tests/test_taint_verified.py).

---

## 1. Rocq Proof and Axiom Boundary

### 1.1 Toolchain and Composition

- **Stack:** Track B (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, OCaml `5.5.2`, Zarith `1.14`), pinned in [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq).
- **Layer Cache Parity:** All `RUN` layers before `LABEL` in [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) are byte-identical to sibling Track B Dockerfiles (verified by the test suite).
- **Read-Only Sibling Composition:** `TaintVerified` composes read-only on `HptmapVerified`, `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `ModelVerified` (`MemoryZone`, `LmapBitwise`) without modifying any sibling directory.
- **Offline Execution:** Every Docker build and test run uses `--network=none` and `docker cp` into a writable `/tmp/work` directory (never `-v` bind mounts on OneDrive).

### 1.2 Six-Gate Verification (`verify.sh`)

[`./rocq/verify.sh`](./rocq/verify.sh) enforces six gates:

1. **`source_hygiene`:** Comment-stripped scan across every `.v` file verifying zero `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context`, or `Abort`; LF line endings; zero solver cache files (`.lia.cache`, `.nia.cache`, `.nra.cache`); shim parity.
2. **`clean_build`:** Isolated `dune build` of the six sibling theories (`HptmapVerified` plus the five core/model siblings) and `TaintVerified` from scratch.
3. **`assumption_audit`:** Every `Theorem` across all `Taint*.v` and `NegativeWitnesses.v` files is audited with `Print Assumptions`. Core theories (`TaintZone.v`, `TaintTypes.v`, `TaintState.v`, `TaintDomain.v`, `TaintEngineHooks.v`, `TaintCexp.v`, `TaintApi.v`, `NegativeWitnesses.v`) are 100% `Closed under the global context` (zero axioms). CompCert bridge theorems in `TaintCompCertBridge.v` may only depend on the standard CompCert `Stdlib` axioms (`ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic`, `FunctionalExtensionality.functional_extensionality_dep`) and CompCert's `Events.external_functions_sem` / `Events.inline_assembly_sem` parameters. Zero custom axioms are permitted anywhere.
4. **`extraction_hygiene`:** Compares the fresh extractions of `Extract.v` and `ExtractDiff.v` byte for byte with [`./rocq/extracted/taint_core_rocq.ml`](./rocq/extracted/taint_core_rocq.ml), [`./rocq/extracted/taint_core_rocq.mli`](./rocq/extracted/taint_core_rocq.mli), [`./rocq/extracted/taint_diff_rocq.ml`](./rocq/extracted/taint_diff_rocq.ml) and [`./rocq/extracted/taint_diff_rocq.mli`](./rocq/extracted/taint_diff_rocq.mli) (no other file is allowed in `extracted/`, and the script never rewrites it), and scans them for zero `Obj.magic`, zero `assert false`, zero physical equality (`==`), and zero mutable references (`ref`, `:=`, `mutable`). It also checks that `Extract.v` and `ExtractDiff.v` state the same directives, that neither states a theorem and only `Extract.v` audits assumptions, that every root of `Extract.v` is a root of `ExtractDiff.v`, and that every block of `taint_core_rocq.{ml,mli}` appears verbatim in `taint_diff_rocq.{ml,mli}`.
5. **`ocaml_compile_and_smoke`:** Compiles [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), `taint_core_rocq.{mli,ml}` and `taint_diff_rocq.{mli,ml}` with `ocamlfind ocamlopt -package zarith -linkpkg`, checks the 42 roots of `taint_core_rocq` against a typed signature and the `144` `api_*` values of `taint_diff_rocq` against `TaintApi.v`, and runs the resulting program.
6. **`negative_witnesses_and_report`:** Audits negative witness theorems for all `8` confirmed defects (`#33`, `#34`, `#43`..`#48`) and writes [`./rocq/rocq_report.json`](./rocq/rocq_report.json).

### 1.3 Verified Proof Inventory

From [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (`61.90` s offline clean build):

| File | Lines | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [`./rocq/TaintZone.v`](./rocq/TaintZone.v) | 1,408 | 42 | 20 | `HptmapVerified` canonical Patricia-tree bit-zones (`tzone`) and `stmt_set := pset` with O(1) `*_hc` operations |
| [`./rocq/TaintTypes.v`](./rocq/TaintTypes.v) | 751 | 31 | 23 | Taint lattice, `LmapBitwise` taint maps, `MTMap` Patricia tree, `taint_hc_hooks`, relational `gamma_single_rel` / `gamma_multi_rel` |
| [`./rocq/TaintState.v`](./rocq/TaintState.v) | 1,849 | 59 | 28 | Single- and multi-taint lattice, strong/weak writes, `Mem_exec` `relate`/`filter`/`reuse`, and `*_hc` proofs |
| [`./rocq/TaintDomain.v`](./rocq/TaintDomain.v) | 1,800 | 37 | 19 | Transfer soundness, recursive `start_call`/`finalize_call` (`z_rename_bases`), ACSL taint/untaint, `logic_assign`, `auto_taint_buf` (`ts` & `mt`), `_upstream` models |
| [`./rocq/TaintEngineHooks.v`](./rocq/TaintEngineHooks.v) | 502 | 18 | 2 | Eva engine drop-in decisions: `#34` extended Mem_exec bases and `mt_reuse_extended_sound`; `#48` merge predicate (`partitions_must_merge`), scope preservation elsewhere, merged post-dominator assignment (weak and strong) |
| [`./rocq/TaintCexp.v`](./rocq/TaintCexp.v) | 1,197 | 31 | 1 | Hash-consed `_hc` transfer suite, `mt_all_assumes`, secure-flow interference, logic-assign fold, auto-taint algebra, ACSL `\tainted*` evaluator/reducer (`verified_taint.ml`: `1,014 -> 499` LoC) |
| [`./rocq/TaintApi.v`](./rocq/TaintApi.v) | 838 | 32 | 0 | `143` exported `api_*` operations + `api_exported_ops`; the `3` Frama-C-facing compositions `api_mt_{assign,assume,logic_assign_deps}_hc_opt` with their `None`/`Some` equations, `_hc` equalities and well-formedness |
| [`./rocq/TaintCompCertBridge.v`](./rocq/TaintCompCertBridge.v) | 1,646 | 25 | 33 | Upstream CompCert `3.18` `ClightBigstep` two-execution non-interference bridge |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 422 | 21 | 3 | Closed refutation + fixed-spec theorems for all `8` defects (`#33`, `#34`, `#43`..`#48`) plus `#33` recursion-substitution/argument-swap companions |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 472 | 0 | 0 | `Print Assumptions` audit (`296` Theorems), extraction directives, and extraction of `taint_core_rocq` (`42` roots: the `42` values Frama-C names) |
| [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) | 265 | 0 | 0 | Extraction of `taint_diff_rocq` (`145` roots: the `144` `TaintApi` values of the differential harness and `IntIntervals.insert_itv`), same directives |
| **Total** | **11,150** | **296** | **129** | **`425` proved statements, `0` `Admitted`, `278` closed, `18` CompCert/`Stdlib.Reals`-only, `0` unexpected axioms** |

### 1.4 CompCert `3.18` Bridge Boundary

[`./rocq/TaintCompCertBridge.v`](./rocq/TaintCompCertBridge.v) imports upstream `coq-compcert.3.18` modules directly (`compcert.common.{Values,Memory,Globalenvs,Events}`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`) with zero manual CompCert mirrors. Its non-interference bridge theorem is big-step (quantifying over terminating `ClightBigstep.exec_stmt` executions) and covers `Sskip`, `Sset`, `Sassign`, `Ssequence`, `Sifthenelse`, `Sloop`, and `Scall` / `eval_funcall`. Non-terminating executions (termination-sensitive non-interference) and timing side channels are outside the stated claim.

---

## 2. OCaml Extraction and Shim Audit

- **Extracted Files:** [`./rocq/Extract.v`](./rocq/Extract.v) extracts `42` roots, the `42` values that a Frama-C file names (`41` `TaintApi.api_*` operations and `IntIntervals.insert_itv` of `OffsetmapVerified`), to [`./rocq/extracted/taint_core_rocq.ml`](./rocq/extracted/taint_core_rocq.ml) (`2,769` lines) and [`./rocq/extracted/taint_core_rocq.mli`](./rocq/extracted/taint_core_rocq.mli) (`912` lines): this is the module Frama-C links. [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) states the same directives and extracts `145` roots, the `143` `api_*` operations, `api_exported_ops` and `IntIntervals.insert_itv` (so every root of `Extract.v`), to [`./rocq/extracted/taint_diff_rocq.ml`](./rocq/extracted/taint_diff_rocq.ml) (`4,932` lines) and [`./rocq/extracted/taint_diff_rocq.mli`](./rocq/extracted/taint_diff_rocq.mli) (`1,693` lines), which the differential harness links. Gate 4 checks that every block of `taint_core_rocq.{ml,mli}` appears verbatim in `taint_diff_rocq.{ml,mli}`, so the code Frama-C links is code the harness runs.
- **Shim:** [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` lines) is SHA-256 identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) (checked mechanically by [`./tests/test_taint_verified.py`](./tests/test_taint_verified.py)). No float shim and no C FFI stubs are used.
- **Trusted Components:** Rocq `9.2.0` kernel and extraction mechanism, upstream CompCert `3.18` definitions, OCaml `5.5.2` compiler/runtime (`ocamlopt`), Zarith `1.14` / GMP, [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), and the faithfulness of the relational concretization `gamma_single_rel` / `gamma_multi_rel` and `_upstream` models to Frama-C `34.0~beta`'s `taint_domain.ml`.
- **Outside the Proof TCB:** [`./diff/c99_taint_oracle.c`](./diff/c99_taint_oracle.c), [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), and [`./tests/test_taint_verified.py`](./tests/test_taint_verified.py) are independent checking harnesses; a bug in them cannot invalidate a Rocq theorem.

---

## 3. Differential Suite and C99 Oracle Audit

- **Part A (C99 Paired-Input Oracle):** [`./diff/c99_taint_oracle.c`](./diff/c99_taint_oracle.c) (`60` programs, `132` paired-input verdicts) is compiled four ways (`gcc`/`clang`, `-O2`/`-O0`, `-std=c99 -Wall -Wextra -Werror`) plus `clang -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`. All five binaries produce byte-identical output with zero sanitizer diagnostics.
- **Parts B-C (Live Frama-C Eva):** Live `frama-c -eva -eva-domains taint` is checked on the `60` oracle programs and `80` seeded C99 paired-input snippets across three configurations (`default`, `-eva-slevel`, `-eva-no-memexec`). Every concretely differing variable (`P ... 1`) must be reported tainted (`Unknown` for `!\tainted(v)`). The single miss on `prog_31` under `-eva-slevel 16` uncovered live defect `#48` (`bug_taint_slevel_one_sided_branch_drops_taint`); all other `875` checks across Parts B and C have zero unexplained misses.
- **Part E coverage:** [`./diff/diff_report.json`](./diff/diff_report.json) lists the `143` `api_*` operations of `taint_diff_rocq` (`api_exported_ops = 143`) and none missing: `110` have at least one assertion on their result (property, twin, lattice-law, non-interference, reference or defect-contrast checks), and `33` are called with no assertion (`called_only`), with `0` operation-check failures. The hook operations of [`./rocq/TaintEngineHooks.v`](./rocq/TaintEngineHooks.v) are among the asserted ones; they are also exercised inside the patched Eva by [`../dropin-integration/engine_patch/`](../dropin-integration/engine_patch/README.md).
- **Part D (Live Defect Replay + Direct OCaml):** All `8` confirmed live Frama-C `34.0~beta` soundness defects (`#33`, `#34`, `#43`..`#48`) are replayed live on `frama-c -eva -eva-domains taint` (`8/8` reproduced), alongside `12` direct OCaml checks on `Eva__Taint_domain` (`0` failures).
- **Part E (Extracted `Taint_diff_rocq`):** Links `taint_diff_rocq` (`ExtractDiff.v`, which holds every definition of `taint_core_rocq`), runs all `143` exported `api_*` operations (`110` with at least one assertion on their result, `33` called with none, `0` failures), runs `2,600` randomized lattice/algebraic law checks (`0` failures), `4,800` randomized two-execution non-interference checks (`0` failures), and contrasts all `7` extracted `_upstream` bug models against the verified operations (`7/7` upstream models reproduce and verified operations fix).
