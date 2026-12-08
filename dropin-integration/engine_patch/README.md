# Engine drop-in: Eva engine hooks for taint (#34, #48)

Two taint defects remain with the Track 1 `verified-taint` plugin, because they live in Eva's native engine code rather than in a leaf domain:

- GitHub #34 (`bug_taint_memexec_acsl_taint_dropped`): `mem_exec.ml` computes the bases of a cached call from C `Inout` only. A cache hit therefore drops the taint that an ACSL `/*@ taint g; */` of the callee puts on `g`.
- GitHub #48 (`bug_taint_slevel_one_sided_branch_drops_taint`): trace partitioning keeps the two traces of a one-sided tainted test apart past its post-dominator. Each trace closes the tainted scope on its own, and `!\tainted(x)` is proved `Valid`.

This directory patches Eva itself, on Frama-C `master` `438c6df4c2` (`35.0~~dev`, image `framac-dropin-src:local`). Both engine decisions are delegated to the Rocq-verified `Taint_core` extracted from [`../../taint-verified/`](../../taint-verified/README.md). With the patch, both defects become sound (`Unknown`) inside a real `frama-c -eva` analysis, both with native `taint` and with the Track 1 `verified-taint` plugin built with a 9-line hook overlay. With the patched engine, the overlay plugin is sound on every reproducer of the 8 catalogued taint defects (#33, #34, #43-#48). The proofs cover the two engine decisions; the overlay and the glue are unverified. What is proved and what is unverified glue is in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).

## Files

| File | Role |
| :--- | :--- |
| [`./verified-engine.patch`](./verified-engine.patch) | 8 files of `plugins/eva/src`, +190/-1 lines: new `utils/engine_taint_hooks.ml(i)` (verified decisions and the assume-probe registry); `engine/mem_exec.ml` (#34); `partitioning/trace_partitioning.ml` and `partition.ml(i)` (#48); `domains/taint_domain.ml` (records annotation-written bases, registers its assume probe); `dune` (links the core) |
| [`./verified-taint-overlay.patch`](./verified-taint-overlay.patch) | Build-time overlay of the read-only Track 1 `verified_taint.ml`: +9 lines, the same two hook calls as the native domain (record written bases, register the assume probe) |
| [`./build_overlay_plugin.sh`](./build_overlay_plugin.sh) | Copies `../eva_plugins/` to a temporary directory, applies the overlay to the copy (`git apply --check` first) and builds the plugin there; `../eva_plugins/` is never modified |
| [`./verified_engine_cores.dune`](./verified_engine_cores.dune) | Library `frama-c.verified_engine_cores` built from the extracted `taint_core_rocq.ml(i)` and `zarith_shim.ml` |
| [`./apply_engine_patch.sh`](./apply_engine_patch.sh) | Copies the extracted core read-only into `src/verified_engine_cores/`, then `git apply --check` + `git apply` |
| [`./run_engine_dropin.sh`](./run_engine_dropin.sh) | End-to-end run: native phase, patch + rebuild + install, patched phase (including the overlay plugin), report |
| [`./engine_report.py`](./engine_report.py) | `replay` (case statuses), `bench` (C99 corpus), `report` (comparison and classification) |
| [`./reproducers/`](./reproducers/expect.json) | 13 engine reproducer programs (16 cases) and `expect.json`: per-case expectations, plus the classification of the upstream tests that differ from native |
| [`../reports/engine_dropin_report.json`](../reports/engine_dropin_report.json) | Report of the last offline run |
| [`../tests/test_engine_dropin.py`](../tests/test_engine_dropin.py) | Host tests: patch and overlay hygiene, touched files, report consistency |

## The two hooks

- **#34, Mem_exec.**
  - The `taint`/`taints` annotation interpreter records the bases of the zone it taints, for every function of the current Eva callstack.
  - `store_computed_call` adds those bases to both the cache-key bases and the output bases, through `Taint_core.api_memexec_extend_bases` (proved: `mt_reuse_extended_sound`).
  - A cache hit re-records the callee's bases for its callers. Without this, `e34_nested_hit.c` stays unsound.
- **#48, partitioning.**
  - Before the transfer of a statement, `Trace_partitioning.join` asks `Taint_core.api_partitions_must_merge` whether the statement post-dominates a tainted assume of one of the incoming states. If so, it joins the incoming states into one (`Flow.join_all`).
  - The proofs show that partitions only lose their tainted scope at such statements, and that the transfer on the merged state is sound (`partitions_must_merge_if_scope_closed`, `ts_partition_merge_assign_sound`).
- **Domain plugins opt in.**
  - The engine cannot see into an arbitrary domain. `Engine_taint_hooks` therefore keeps a registry of assume probes: a domain registers its `Structure.Key_Domain.key` and a function from its state to the sids of its tainted assume statements. The partitioning hook reads every registered probe whose key is present in the current analysis (`Domain.get key`).
  - The native `taint_domain.ml` registers its probe in the patch. The Track 1 `verified-taint` plugin registers its own, and calls `record_logic_written` from its `taint` extension, through [`./verified-taint-overlay.patch`](./verified-taint-overlay.patch), applied at build time by [`./build_overlay_plugin.sh`](./build_overlay_plugin.sh).
  - The overlay only builds against the patched engine, since it calls `Eva__Engine_taint_hooks`.

## Results

Offline run in an ephemeral `--network=none` container (`BENCH_RUNS=5`, `PTESTS_REPS=3`). The patched Frama-C rebuilds and installs in 30.0 s.

### #34 and #48 reproducers and controls (native `taint`)

| Case | Option | Native | Patched |
| :--- | :--- | :---: | :---: |
| `34-memexec-acsl` (line 32) | default | Valid (unsound) | Unknown |
| `34-memexec-acsl-first-call` (line 28) | default | Unknown | Unknown |
| `34-memexec-acsl-no-memexec` (line 32) | `-eva-no-memexec` | Unknown | Unknown |
| `34-memexec-acsl-control` (line 33) | default | Valid | Valid |
| `48-slevel-one-sided` (line 27) | `-eva-slevel 2` | Valid (unsound) | Unknown |
| `48-slevel-one-sided-y` (line 28) | `-eva-slevel 2` | Unknown | Unknown |
| `48-slevel-one-sided-no-slevel` (line 27) | default | Unknown | Unknown |

All 47 cases meet their expectation. That is the 31 Track 1 taint cases of [`../reproducers/taint/cases.json`](../reproducers/taint/cases.json) plus the 16 engine cases.

- **Defect cases that flip from unsound `Valid` to `Unknown`:** 12.
  - #34: `34-memexec-acsl` and `e34-nested-hit`.
  - #48: `48-slevel-one-sided` and the variants `e48-later-write`, `e48-nested-else`, `e48-outer-loop`, `e48-partition-history` (no slevel), `e48-postdom-call`, `e48-split-annot`, `e48-tainted-break`, `e48-tainted-continue` and `e48-tainted-loop`.
- **Controls:** none changes, including the precision control `e48-untainted-split` (`Valid` in both).
- **Other Track 1 defect cases** (#33, #43-#47): they live in the domain, not in the engine, and are unchanged by this patch.

### Track 1 `verified-taint` plugin with the overlay

Every case is also replayed with the `verified-taint` plugin, three ways: built unmodified against the native engine, built unmodified against the patched engine (`patched_engine_plain`), and built with the overlay against the patched engine (`patched_engine_overlay`).

- **All 47 cases meet their expectation with the overlay**, and no defect case stays unsound. The plugin already fixes #33 and #43-#47 in its domain; with the overlay it is sound on #34 and #48 too, so it is sound on every reproducer of the 8 catalogued taint defects.
- **The overlay changes exactly the 12 engine defect cases** listed above (unsound `Valid` to `Unknown`), and no control.
- **Without the overlay, the engine patch changes no plugin case**, which shows the hooks act only through the registered probes and the recorded bases.

See limit 3 in [`./TCB_AUDIT.md`](./TCB_AUDIT.md).

### Frama-C's own suites (`plugins/eva/tests/secure_flow`, `plugins/eva/tests/value`)

There is no `plugins/eva/tests/taint` directory on master. The taint tests are `tests/secure_flow` and `value/taint.c`, `multi_taint.c` and `secureflow.c`. Of 630 test cases, 625 give byte-identical result files and 5 differ; all 5 are classified in [`./reproducers/expect.json`](./reproducers/expect.json), with 0 unexpected regressions.

- **Soundness fix (1):** `secure_flow/malloc3.0`. Native evaluates two checks on separate traces and reports them `invalid`, although they are concretely true; the patched run never does. Two new `Unknown` memory alarms come from the joined pointers.
- **Precision (4):** `secure_flow/loop3.0`, `loop4.0`, `loop5.0` and `value/taint.0`.
  - The merge at a loop head that closes a tainted scope removes per-partition progress messages, and in `taint.0` it widens two cvalue final values.
  - In `taint.0` the call to `taints` is recomputed instead of reused, because its taint annotations now belong to the Mem_exec cache key.
  - The consolidated status of every property is unchanged.

Timing of `secure_flow`, median of 3 forced runs: 7.74 s native, 8.48 s patched (x1.096). The three runs range from 7.61 s to 7.92 s native and from 7.64 s to 8.60 s patched, so the ranges overlap; these are wall-clock times of a whole ptests suite on a shared host.

### C99 corpus (20 programs, `-eva-domains cvalue` and `cvalue,taint`)

| Config | Median overhead | Geomean overhead | Same statuses | Same alarm count | Soundness misses (native / patched) |
| :--- | ---: | ---: | ---: | ---: | :---: |
| `cvalue` | x1.016 | x1.022 | 20/20 | 20/20 | 0 / 0 |
| `cvalue,taint` | x1.011 | x1.022 | 20/20 | 20/20 | 0 / 0 |

GC counters for every program are in the report.

## Reproducing

All runs are offline. Use `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` into a writable `/tmp/work` copy; never use `-v` bind mounts on OneDrive. The tar must contain `dropin-integration/` and the `rocq/` directories of `taint`, `fval`, `inout-sign`, `equality` and `symbolic-locs` (the plugin build compiles every Track 1 core):

```powershell
$cid = docker create --network=none framac-dropin-src:local bash -lc 'mkdir -p /tmp/work && cd /tmp/work && tar xf /tmp/src.tar && bash dropin-integration/engine_patch/run_engine_dropin.sh /tmp/work /tmp/eout'
```

```powershell
docker cp src.tar "${cid}:/tmp/src.tar"; docker start -a $cid; docker cp "${cid}:/tmp/eout" eout; docker rm -f $cid
```

Then copy `eout/engine_dropin_report.json` to [`../reports/`](../reports/engine_dropin_report.json). After classifying new differences, rebuild the report from a run directory with `python engine_report.py report <run dir> <report.json>`. Host checks:

```powershell
pytest dropin-integration/tests/test_engine_dropin.py taint-verified/tests
```
