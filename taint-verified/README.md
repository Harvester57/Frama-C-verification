# `Taint_core`: Formally Verified Model of the Eva Taint Domain

`Taint_core` is a Rocq `9.2.0` formalization of the "taint" abstract domain of Frama-C `34.0~beta` Eva (`frama-c-eva/core/domains/taint_domain.ml`, option `-eva-domains taint`). It models the three-point taint lattice (`Untainted < Indirect < Direct`), bit-granular taint maps over `ModelVerified.LmapBitwise` and `ModelVerified.MemoryZone`, single-taint and multi-namespace taint states (data zones, control zones, active `assume_stmts`, and `tainted_call`), expression and lvalue taint evaluation, strong and weak assignments, control-taint propagation across branches and calls, ACSL taint/untaint annotations, `assigns` / `logic_assign` specifications, automatic buffer tainting, interprocedural recursion scoping, and `Mem_exec` `relate`/`filter`/`reuse`. It is proved sound with respect to a relational two-execution non-interference concretization `gamma_taint`, extracted to OCaml `5.5.2`, bridged directly to upstream CompCert `3.18` `Clight` / `ClightBigstep` (zero manual CompCert mirrors), and tested differentially against live Frama-C `34.0~beta` and a 4-way C99 paired-input non-interference oracle. It follows the unified Track B stack of [`../AGENTS.md`](../AGENTS.md).

The differential and oracle figures below come from [`./diff/diff_report.json`](./diff/diff_report.json) (written by [`./diff/run_diff.sh`](./diff/run_diff.sh)), and the Rocq proof gates are checked by [`./rocq/verify.sh`](./rocq/verify.sh) and [`./tests/test_taint_verified.py`](./tests/test_taint_verified.py).

---

## File Index

| File | Role |
| :--- | :--- |
| [`./rocq/TaintTypes.v`](./rocq/TaintTypes.v) | Taint lattice (`Untainted < Indirect < Direct`), `LmapBitwise` taint maps (`taint_lmb`), `single_taint_state`, `multi_taint_state`, and two-execution relational non-interference concretization `gamma_single_rel` / `gamma_multi_rel` |
| [`./rocq/TaintState.v`](./rocq/TaintState.v) | Well-formedness and soundness of `empty`, `top`, `join`, `widen`, `narrow`, `is_included`, `is_tainted`, `taint_names_by_kind`, strong/weak writes (weak writes never untaint), `remove_bases`, and `Mem_exec` `relate`/`filter`/`reuse` |
| [`./rocq/TaintDomain.v`](./rocq/TaintDomain.v) | Transfer soundness for expression/lvalue dependencies, `assume`, `assign` / `assign_loc`, `start_call` / `finalize_call`, recursive `start_call` / `finalize_call` (`z_rename_bases`), `enter_scope` / `leave_scope`, ACSL taint/untaint, `logic_assign`, `auto_taint_buf` (`ts` & `mt`), and faithful `_upstream` bug models |
| [`./rocq/TaintEngineHooks.v`](./rocq/TaintEngineHooks.v) | Eva engine drop-in decisions for `#34` (Mem_exec cache-key/output bases extended with ACSL-written bases, `mt_reuse_extended_sound`) and `#48` (merge partitions exactly where a tainted scope closes, merged post-dominator assignment sound for weak and strong updates), used by [`../dropin-integration/engine_patch/`](../dropin-integration/engine_patch/) |
| [`./rocq/TaintApi.v`](./rocq/TaintApi.v) | Non-dependent OCaml extraction API exporting `100` `api_*` operations plus `api_exported_ops` |
| [`./rocq/TaintCompCertBridge.v`](./rocq/TaintCompCertBridge.v) | Two-execution Clight non-interference bridge over upstream CompCert `3.18` `ClightBigstep.exec_stmt` (`Sskip`, `Sset`, `Sassign`, `Ssequence`, `Sifthenelse`, `Sloop`, `Scall` / `eval_funcall`) |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | Closed refutation (`refute_buggy_*`) and fixed-spec (`fixed_*_satisfies_spec`) theorems for all `8` confirmed Frama-C `34.0~beta` `Taint_domain` soundness defects (`#33`, `#34`, `#43`..`#48`), plus `#33` recursion-substitution and argument-swap companions |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` audit for all `187` Theorems and OCaml extraction directives |
| [`./rocq/extracted/taint_core_rocq.ml`](./rocq/extracted/taint_core_rocq.ml), [`./rocq/extracted/taint_core_rocq.mli`](./rocq/extracted/taint_core_rocq.mli) | Committed OCaml extraction (`2,856` and `1,015` lines; zero `Obj.magic`, zero `assert false`, zero `==`, zero mutable references) |
| [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) | Zarith shim, byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) |
| [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json) | Six-gate offline Rocq verification script and machine-readable proof report (`270` proved statements, `0` `Admitted`, `0` custom axioms) |
| [`./diff/c99_taint_oracle.c`](./diff/c99_taint_oracle.c) | 4-way (`gcc`/`clang`, `-O2`/`-O0`) + ASan/UBSan paired-input non-interference C99 oracle (`60` programs, `132` paired-input verdicts) |
| [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json) | 5-part (Parts A-E) differential test suite and machine-readable report |
| [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) | Image `taint-rocq:local` (byte-identical `RUN` layers before `LABEL` for Docker layer-cache sharing) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base audit |
| [`./tests/test_taint_verified.py`](./tests/test_taint_verified.py) | Host unit tests and offline Docker integration tests |
| [`../docs/PLAN_TAINT_VERIFIED.md`](../docs/PLAN_TAINT_VERIFIED.md) | Architecture and verification plan |

---

## Scope: 100 Exported Operations

[`./rocq/TaintApi.v`](./rocq/TaintApi.v) exports `100` `api_*` operations (plus `api_exported_ops = 100`):

| Group | Count | Operations |
| :--- | ---: | :--- |
| Taint lattice | 5 | `api_taint_{leb,eqb,join,meet,lat_ops}` |
| Bit-granular `LmapBitwise` taint maps | 11 | `api_tlmb_{empty,top,bottom,find,add_binding,add_binding_loc,join,is_included,remove_base,filter_base}`, `api_ts_to_lmb` |
| Zones and statement sets | 17 | `api_z_{bottom,top,inject,add,join,diff,narrow,is_included,intersects,of_bases}`, `api_zone_memb`, `api_ss_{empty,add,union,inter,included,mem}` |
| Single-taint state | 13 | `api_ts_{empty,top,join,widen,narrow,is_included,intersects,is_in_tainted_scope,bit_taint,write,remove_bases,filter_memexec,reuse_memexec}` |
| Multi-taint state | 12 | `api_mt_{empty,top,join,widen,narrow,is_included,is_tainted,taint_names_by_kind,remove_bases,relate,filter,reuse}` |
| Transfer functions | 28 | `api_ts_{eval_deps,filter_assumes,assume,assign_aux,assign,assign_loc,start_call,finalize_call,rename_bases,start_recursive_call,finalize_recursive_call,acsl_taint,acsl_untaint,logic_assign,auto_taint_buf}`, `api_et_kind`, `api_mt_{assign,assume,start_call,finalize_call,start_recursive_call,finalize_recursive_call,enter_scope,leave_scope,acsl_taint,acsl_untaint,logic_assign,auto_taint_buf}` |
| Faithful `_upstream` models (Part E) | 6 | `api_mt_leave_scope_upstream`, `api_ts_filter_upstream`, `api_ts_is_included_upstream`, `api_ts_start_call_upstream`, `api_ts_logic_assign_upstream`, `api_ts_auto_taint_buf_upstream` |
| Eva engine drop-in hooks (`#34`, `#48`) | 8 | `api_memexec_extend_bases`, `api_{ss,ts,mt}_scope_closes_at`, `api_partitions_must_merge`, `api_ts_merge_partitions`, `api_ts_partition_merge_assign`, `api_ts_slevel_postdom_fixed` |

---

## Summary of Verified & Differential Results

From [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (offline 6-gate `verify.sh`) and [`./diff/diff_report.json`](./diff/diff_report.json) (offline run inside `framac-analysis:latest`, Frama-C `34.0~beta`, OCaml `5.5.2`, seed `42`):

| Stage / Part | Check | Result |
| :--- | :--- | :--- |
| **Rocq 6-gate verification** | `8` `.v` files (`6,785` LoC), `187` Theorems + `83` Lemmas (`270` proved statements) | `6/6` gates passed; `0` `Admitted`; `187/187` `Print Assumptions` audited (`169` closed, `18` CompCert/`Stdlib.Reals`-only, `0` unexpected axioms); `8/8` defects refuted and proved fixed |
| **Part A (C99 paired-input oracle)** | `60` UB-free C99 programs, `811` output lines, `132` paired-input verdicts (`75` concretely tainted, `57` untainted) | Byte-identical across `gcc -O2`, `gcc -O0`, `clang -O2`, `clang -O0` (`-std=c99 -Wall -Wextra -Werror`) and `clang -O1 -fsanitize=address,undefined` (0 sanitizer errors) |
| **Part B (Live Frama-C on oracle)** | 3 configs (`default`, `-eva-slevel 16`, `-eva-no-memexec`), `396` checks total | `0` misses on `default` and `-eva-no-memexec`; `1` miss on `-eva-slevel 16` (`prog_31:p31_0_x`), attributed to newly discovered defect `#48`, `0` unexplained misses |
| **Part C (Generated snippets)** | `80` seeded C99 paired-input snippets, `160` verdicts, 4-way + ASan/UBSan clean, 3 Eva configs (`480` checks) | `0` soundness misses |
| **Part D (Live defects + direct Eva)** | Replay of all `8` confirmed live Frama-C `34.0~beta` defects (`#33`, `#34`, `#43`..`#48`) + `12` direct `Eva__Taint_domain` OCaml checks | `8/8` live defects reproduced; `12/12` direct checks passed (`0` failures) |
| **Part E (Extracted `Taint_core_rocq`)** | `86/86` exported `api_*` ops, `2,600` lattice/algebraic checks, `4,800` concrete two-execution non-interference checks, `7/7` upstream-vs-verified bug contrasts | `0` lattice failures, `0` non-interference failures, `7/7` upstream models reproduce and verified `Taint_core` fixes |

---

## Confirmed Frama-C `34.0~beta` `Taint_domain` Soundness Defects (8)

All defects are tracked as GitHub issues on `Harvester57/Frama-C-verification` (zero ad-hoc upstream bug report files in this repository, per Section 1 of [`../AGENTS.md`](../AGENTS.md)):

| # | GitHub | Defect ID | Upstream Location | Summary |
| ---: | :--- | :--- | :--- | :--- |
| 1 | `#33` | `bug_taint_recursive_unscope_drops_caller_taint` | `taint_domain.ml:476-488,544-548,773-775` | `start_call`/`finalize_call` ignore `_recursion` while `leave_scope` removes caller local bases, wiping caller local taint across recursive calls |
| 2 | `#34` | `bug_taint_memexec_acsl_taint_dropped` | `mem_exec.ml:183,217-232`; `taint_domain.ml:787-805` | `Mem_exec` + `Taint_domain.filter` strips ACSL `/*@ taint g; */` when `g` is outside C `Inout` outputs; cache replay reports `g` untainted |
| 3 | `#43` | `bug_taint_is_included_ignores_assume_stmts` | `taint_domain.ml:232-235` | `LatticeSingleTaint.is_included` ignores `assume_stmts` and `tainted_call`, causing premature loop fixpoint termination and dropping loop control taint |
| 4 | `#44` | `bug_taint_start_call_ignores_callee_fnptr` | `taint_domain.ml:476-488` | `TransferSingleTaint.start_call` ignores tainted indirect function-pointer callees, leaving callee effects and return value untainted |
| 5 | `#45` | `bug_taint_logic_assign_drops_control_and_lhs_taint` | `taint_domain.ml:708-731` | `Domain.logic_assign_per_taint` ignores tainted control scope (`tainted_call`/`assume_stmts`) and tainted LHS address/index dependencies |
| 6 | `#46` | `bug_taint_logic_assign_misclassifies_indirect_as_direct` | `taint_domain.ml:708-731` | `Domain.logic_assign_per_taint` writes indirect-only `\from` dependencies solely into `locs_data`, unsoundly proving `!\tainted_indirectly(out)` |
| 7 | `#47` | `bug_taint_auto_taint_arg_only_first_byte` | `taint_domain.ml:506-513,552-589` | Under `-eva-taint-auto`, `arg_to_zone` uses `sizeof(*arg)` (1 byte for `char *` in `fgets`/`gets`/`scanf`), leaving `buf[1..N-1]` untainted |
| 8 | `#48` | `bug_taint_slevel_one_sided_branch_drops_taint` | `taint_domain.ml:417-436,444-459` | Under `-eva-slevel >= 2`, splitting a one-sided tainted branch (`if (secret) p = &y; *p = 42;`) leaves `p` untainted on the not-taken trace and unsoundly proves `!\tainted(x)` (discovered live by Part B `prog_31`) |

`#34` and `#48` live in Eva's engine (`mem_exec.ml`, trace partitioning), not in the domain, so a leaf domain plugin cannot fix them. [`./rocq/TaintEngineHooks.v`](./rocq/TaintEngineHooks.v) proves the two engine decisions. The Eva engine patch of [`../dropin-integration/engine_patch/`](../dropin-integration/engine_patch/README.md) delegates both decisions to the extracted core. With that patch, Frama-C master turns both defects from unsound `Valid` to `Unknown` inside a real `frama-c -eva` analysis, with native `taint` and with the Track 1 `verified-taint` plugin built with the engine-hook overlay of that directory. With the patched engine, the overlay plugin is sound on every reproducer of the 8 catalogued taint defects ([`../dropin-integration/reports/engine_dropin_report.json`](../dropin-integration/reports/engine_dropin_report.json)).

---

## Reproducing Locally (Offline Docker)

All Docker runs execute offline (`--network=none`) via `docker create` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` into a writable `/tmp/work` copy (never `-v` bind mounts on OneDrive).

```powershell
# Host unit tests (fast, no Docker required)
pytest taint-verified/tests/test_taint_verified.py

# Lint and typecheck
ruff check taint-verified/tests/test_taint_verified.py
ruff format --check taint-verified/tests/test_taint_verified.py
mypy taint-verified/tests/test_taint_verified.py

# Full offline Docker integration tests (verify.sh + run_diff.sh)
$env:FRAMAC_DOCKER_TESTS = "1"
pytest taint-verified/tests/test_taint_verified.py
```
