# Plan: Drop-In Integration of the Verified Cores into Frama-C (completed)

Status: shipped on branch `feat/dropin-integration`. Results: [`../dropin-integration/README.md`](../dropin-integration/README.md). Adapter boundary: [`../dropin-integration/TCB_AUDIT.md`](../dropin-integration/TCB_AUDIT.md).

## Goal

Close Limitation #1 ("isolated prototypes, not yet integrated into Frama-C"). The verified extracted cores run inside real `frama-c -eva` whole-program analyses, against the native code they model. The work replays the live defect reproducers, runs upstream's own Eva suites, and measures time, allocation and precision.

## Architecture

### Track 1: Eva domains through `-load-module` (Frama-C 34.0~beta, no fork)

- **`dropin_common.cmxs`** is built once by [`../dropin-integration/eva_plugins/build.sh`](../dropin-integration/eva_plugins/build.sh). It holds:
  - the single Zarith shim;
  - the float shim and its C stubs, compiled with `-frounding-math`;
  - the four extracted domain cores, compiled read-only from `*-verified/rocq/extracted/`;
  - the shared glue (base ids, type interning, location views).
  Linking the cores once lets several verified domains load in the same run.
- **One adapter `.cmxs` per domain** (`verified_sign`, `verified_equality`, `verified_taint`, `verified_symbolic_locs`). Each registers a leaf domain with `Eva.Domain.register`, or `register_functor` for equality, at the native priority.
  - The domain state is the core's state type.
  - Lattice, transfer, scope, recursion and Mem_exec hooks call the core.
  - The adapter only converts Frama-C inputs and mirrors the native domain's Frama-C plumbing (valuation reads, options, ACSL hooks), so the comparison with native isolates the core.
- **`dropin_profile.cmxs`** writes `Gc.quick_stat` at exit. It is loaded in native and verified runs alike.
- **Drivers.**
  - [`../dropin-integration/eva_plugins/plugin_bench.py`](../dropin-integration/eva_plugins/plugin_bench.py) replays `reproducers/*/cases.json` (native and verified, expectations on `-report-csv` statuses or crashes) and benchmarks the corpus and the scaling series.
  - [`../dropin-integration/eva_plugins/plugin_report.py`](../dropin-integration/eva_plugins/plugin_report.py) writes `reports/plugin_bench_report.json`.

### Track 2: kernel source replacement (Frama-C master 438c6df4c2)

- **Image.** `framac-dropin-src:local` was built once, with network, from `frama-c/tools/upstream_audit/Dockerfile` and a clone of upstream `master`. Every later run is `--network=none`.
- **Patch.** [`../dropin-integration/kernel_patch/apply_kernel_patch.sh`](../dropin-integration/kernel_patch/apply_kernel_patch.sh) copies `Ival_core`, `Fval_core`, `BuiltinsFloat_core` and the shims into a new library `frama-c.verified_cores` ([`../dropin-integration/kernel_patch/verified_cores.dune`](../dropin-integration/kernel_patch/verified_cores.dune)). It then applies [`../dropin-integration/kernel_patch/verified-kernel.patch`](../dropin-integration/kernel_patch/verified-kernel.patch), which touches six files:
  - `src/kernel/dune` (dependency);
  - `int_interval.ml`: exported operations route to `Ival_core`;
  - `ival.ml`: `backward_mult_int_left`;
  - `float_interval.ml` / `.mli`: a new `Fc_verified` instance of the functor;
  - `fval.ml`: includes `Fc_verified`.
- **Run.** [`../dropin-integration/kernel_patch/run_kernel_dropin.sh`](../dropin-integration/kernel_patch/run_kernel_dropin.sh) runs the native phase, then rebuilds and installs (`dune build @install`, `dune install --release`), then runs the verified phase. Each phase runs:
  - the operation-level probe for #1-#4 and #106;
  - the Eva-level reproducers;
  - upstream `plugins/eva/tests/{value,float,builtins}` with every result file archived;
  - three forced timing runs of those suites;
  - the corpus.
  [`../dropin-integration/kernel_patch/kernel_report.py`](../dropin-integration/kernel_patch/kernel_report.py) compares every test case file by file, and requires each differing test to be classified in `ptests_classification.json`.

### Benchmarks

- [`../dropin-integration/benchmarks/`](../dropin-integration/benchmarks/README.md): 20 UB-free C99 programs.
  - Ground truth: gcc and clang at -O0 and -O2 agree byte for byte, the ASan/UBSan build is clean, Eva covers 100% of `main`, and every concrete value is contained in Eva's result.
  - Coverage: nested loops, aliasing, structs and arrays, recursion with `-eva-unroll-recursive-calls`, slevel, Mem_exec hits, taint sources.
- Generated scaling series `benchmarks/scaling` (N = 8 to 512 tracked globals).

## Deviations From the Request

- **Issue numbers.** The request named Equality "#14-#17"; those are Model_core issues. The Equality issues are #21-#23 (plus #117), and those were replayed. Likewise "Fval_core #4-#6": #5 and #6 are Offsetmap_core issues, and only #4 is Fval_core. #106 (`Float_interval.pow`) belongs to BuiltinsFloat_core, so that core was wired into the kernel too.
- **Registration call.** The request said `Eva.Abstractions.register`. The public API of 34.0~beta is `Eva.Domain.register` / `register_functor` (`Abstractions.Domain`), which is what is used.
- **No `slevel` suite.** Upstream has no `plugins/eva/tests/slevel` directory. Slevel tests live in `value`, which was run.
- **Versions.** Track 2 is built on `master` (`35.0~~dev`, as the request's Dockerfile does); Track 1 runs on `34.0~beta`. The live defects reproduce on both.
- **Partial kernel replacement.** Only operations whose representation matches the cores are replaced. Not replaced: `long double`/real precision, float `widen` and `forward_cast`, rounding to integers, the set layers of `Ival`/`Int_val` (except `backward_mult_int_left`), and enumeration helpers. Native helpers inside the patched files keep calling the native definitions (listed in the TCB audit).
- **Fixes outside the cores.**
  - #33 (taint recursion) and the new #181 (equality recursion substitution) are fixed by audited adapter logic, not by core theorems.
  - #34 and #48 are not fixed: they are in native Mem_exec and trace partitioning.
  - #23 and #3 do not reproduce as whole-program analyses (#3 at the Eva level).
- **#59 reproducer.** The #59 reproducer is not UB-free in every execution (the defect is a missing dangling-pointer alarm). The `nd == 0` run is defined.
- **Fast path.** It is implemented and audited, but gives no measurable speedup. The cores rebuild their lists, so physically equal arguments are rare.
- **Sign assertions.** No corpus assertion needs the sign domain: in 34.0~beta, sign and symbolic locations remove alarms but rarely change the status of an assertion on the same lvalue. The effect of sign shows in alarm counts.
- **Scaling series.** Added to expose per-operation costs that the 0.3 s corpus programs hide.
- **No dune files for Track 1.** The plugins are built by `build.sh` with `ocamlfind ocamlopt -shared`, as the stages' differential probes are. A dune project would need the installed Frama-C dune site and gives nothing extra for four single-file plugins. Track 2 does use dune, as part of Frama-C's own build.
- **Track 2 timing granularity.** The upstream suites are timed as a whole (forced runs through `dev/test.sh`, median of 3), without per-test times or GC counters. Per-program times and GC counters for the verified kernel come from the corpus.
- **`verified-sign` recursion fix during review.** The first benchmark run used a `verified-sign` that handed the core the already-reverted recursion substitution. The core reverted it again, so states were dropped to top after recursive calls with address-taken locals: sound, but lossy. Fixed before the final run. The control `ctl_sign_rec_addr.c` shows the collision warning gone.
- **Source-image Dockerfile.** It is copied in as [`../dropin-integration/kernel_patch/Dockerfile.src`](../dropin-integration/kernel_patch/Dockerfile.src), so that `kernel_patch/` is self-contained.

## Shipped Results (from the reports)

- **Track 1.**
  - 54 reproducer cases (24 defect, 29 control, 1 not reproduced); all expectations hold.
  - 14 catalogued live defects eliminated in live Eva, plus the new #181.
  - 0 soundness misses over 538 checked concrete values.
  - Median overhead 1.00x to 1.03x per domain on the corpus; up to 5.04x (sign) and 3.83x (equality) at N = 512.
- **Track 2.**
  - All 5 probed kernel operations are sound with the verified kernel and unsound natively; #4 and #106 are fixed in live Eva.
  - 671 upstream test cases: 668 identical, 3 float precision differences, 0 unexpected regressions.
  - Time ratio 0.99 on the suites and on the corpus.
- **New issues.** [#180](https://github.com/Harvester57/Frama-C-verification/issues/180) (kernel crash on `private`/`public` attributes on formals) and [#181](https://github.com/Harvester57/Frama-C-verification/issues/181) (equality `finalize_call` ignores the recursion substitution), labelled `bug` and `upstream-pending`; #181 is also labelled `soundness`.

## Follow-Up Work

- Refine the cores' association lists to verified balanced maps (the measured bottleneck).
- Prove a renaming-aware `finalize_call` for Equality and Taint; model Mem_exec output bases (#34).
- Export the taint core's slevel fix (#48) and add an engine hook.
- Tighten the verified transcendental bounds before replacing native `pow`, `sin` and `cos` in production.
