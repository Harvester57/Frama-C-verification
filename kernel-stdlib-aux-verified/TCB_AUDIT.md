# Trusted Computing Base Audit: `KernelStdlibAux_core`

This audit covers `kernel-stdlib-aux-verified/` (Stage 47), validated against
Frama-C 35.0~~dev (Bromine), commit `438c6df4c2`, in `framac-dropin-src:local`.

## 1. Proof Checker and Libraries

- **Rocq.** The Rocq 9.2.0 kernel checks all 13 modules in a clean offline
  `dune build -j 4` (gate 2 of [rocq/verify.sh](./rocq/verify.sh)). The image
  is [docker/Dockerfile.rocq](./docker/Dockerfile.rocq). Its Track B `RUN`
  layers before `LABEL` are byte-identical to those of
  [../parser-verified/docker/Dockerfile.rocq](../parser-verified/docker/Dockerfile.rocq)
  and
  [../acsl-typing-verified/docker/Dockerfile.rocq](../acsl-typing-verified/docker/Dockerfile.rocq).
- **Rocq libraries.** `rocq-stdlib` 9.2.0 provides `ZArith`, `QArith`, `List`,
  `Bool`, `Lia`, `Lra`, `Reals`, and `Qreals`.
- **CompCert.** Upstream `coq-compcert` 3.18 is imported directly with zero
  local mirrors:
  - `compcert.lib.Integers` (`Byte`, `Int`, `Int64`) in
    [rocq/KsaLibcCore.v](./rocq/KsaLibcCore.v),
    [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v),
    [rocq/KsaApi.v](./rocq/KsaApi.v), and
    [rocq/KsaCompCertBridge.v](./rocq/KsaCompCertBridge.v).
  - Full CompCert C/Clight semantics strictly in
    [rocq/KsaCompCertBridge.v](./rocq/KsaCompCertBridge.v):
    `compcert.lib.{Coqlib,Maps,Integers,Floats}`,
    `compcert.common.{AST,Values,Memdata,Memory,Events}`, and
    `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`.
- **Flocq.** `coq-flocq` 4.2.2 (`Flocq.Core.Core`, `Flocq.IEEE754.Binary`,
  `Flocq.IEEE754.Bits`) is imported in
  [rocq/KsaLibcMath.v](./rocq/KsaLibcMath.v) and
  [rocq/KsaCompCertBridge.v](./rocq/KsaCompCertBridge.v) to ground IEEE-754
  binary32 and binary64 arithmetic (`B2R`, `b32_of_bits`, `b64_of_bits`,
  `Bsqrt`, exponent/mantissa bounds).
- **Section hypotheses.** Zero `Section`-scoped `Variable` or `Hypothesis`
  declarations exist in any `.v` file; gate 1 of
  [rocq/verify.sh](./rocq/verify.sh) rejects all top-level axioms, parameters,
  conjectures, aborts, and `Admitted` proofs.

## 2. Axiom Audit

[rocq/Extract.v](./rocq/Extract.v) executes `Print Assumptions` on every one of
the 406 top-level `Theorem` declarations across the 12 proof modules, and gate
3 of [rocq/verify.sh](./rocq/verify.sh) parses and enforces a strict per-file
assumption ceiling (`closed` for 10 core modules, `reals` for
`KsaLibcMath.v`, and `reals_compcert` exclusively for `KsaCompCertBridge.v`):

- **380 / 406 theorems** are strictly `Closed under the global context`:
  all theorems of [rocq/KsaBase.v](./rocq/KsaBase.v) (13),
  [rocq/KsaVariadic.v](./rocq/KsaVariadic.v) (66),
  [rocq/KsaAnalysisCore.v](./rocq/KsaAnalysisCore.v) (12),
  [rocq/KsaAnalysis.v](./rocq/KsaAnalysis.v) (17),
  [rocq/KsaPrintingCore.v](./rocq/KsaPrintingCore.v) (10),
  [rocq/KsaPrinting.v](./rocq/KsaPrinting.v) (18),
  [rocq/KsaLibcCore.v](./rocq/KsaLibcCore.v) (20),
  [rocq/KsaLibcPosix.v](./rocq/KsaLibcPosix.v) (69),
  [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (76), and
  [rocq/KsaApi.v](./rocq/KsaApi.v) (24), plus 41 of 52 theorems in
  [rocq/KsaLibcMath.v](./rocq/KsaLibcMath.v) and 14 of 29 theorems in
  [rocq/KsaCompCertBridge.v](./rocq/KsaCompCertBridge.v).
- **24 / 406 theorems** depend solely on the standard `Stdlib.Reals` allowlist
  (`ClassicalDedekindReals.sig_not_dec`,
  `ClassicalDedekindReals.sig_forall_dec`,
  `FunctionalExtensionality.functional_extensionality_dep`,
  `Classical_Prop.classic`):
  - 11 in [rocq/KsaLibcMath.v](./rocq/KsaLibcMath.v) (Flocq `B2R` / `Rsqrt` /
    `exp` IEEE-754 proofs):
    - `KsaLibcMath.refute_frexp_post_upstream_b64`
    - `KsaLibcMath.refute_frexp_post_upstream_b32`
    - `KsaLibcMath.frexp_normalized_mantissa_sound`
    - `KsaLibcMath.no_binary_float_sqrt_two`
    - `KsaLibcMath.refute_sqrt_post_upstream_b32`
    - `KsaLibcMath.refute_sqrt_post_upstream_b64`
    - `KsaLibcMath.sqrt_post_verified_b32_sound`
    - `KsaLibcMath.sqrt_post_verified_b64_sound`
    - `KsaLibcMath.refute_sqrtf_two_concrete_b32`
    - `KsaLibcMath.refute_expf_lo_up_underflows_flt_min`
    - `KsaLibcMath.refute_powf_ten_40_exceeds_binary32`
  - 13 in [rocq/KsaCompCertBridge.v](./rocq/KsaCompCertBridge.v) (CompCert
    `Float` / `Float32` / `Cop` / `Memory` / `Memdata` bridges):
    - `KsaCompCertBridge.bridge_default_arg_promote_sem_cast_float`
    - `KsaCompCertBridge.bridge_default_arg_promote_sem_cast_narrow_int`
    - `KsaCompCertBridge.bridge_default_arg_promote_int_preserves_val`
    - `KsaCompCertBridge.bridge_undef_seq_no_conflict_mem_commute`
    - `KsaCompCertBridge.bridge_undef_seq_clight_eval_var_invariant`
    - `KsaCompCertBridge.bridge_logic_deps_mem_store_noninterference`
    - `KsaCompCertBridge.bridge_printing_float_bits_roundtrip`
    - `KsaCompCertBridge.bridge_memset_memchr_compcert_store_load`
    - `KsaCompCertBridge.bridge_imaxdiv_compcert_int64_divs`
    - `KsaCompCertBridge.bridge_frexp_compcert_float_cmp`
    - `KsaCompCertBridge.bridge_sqrt_compcert_float_sqrt`
    - `KsaCompCertBridge.bridge_finite_double_compcert_to_bits`
    - `KsaCompCertBridge.bridge_be_cas_compcert_memdata`
- **2 / 406 theorems** (both strictly in
  [rocq/KsaCompCertBridge.v](./rocq/KsaCompCertBridge.v)) additionally reference
  upstream CompCert `Events` parameters (`Events.external_functions_sem`,
  `Events.inline_assembly_sem`) inherited from `ClightBigstep.exec_stmt`:
  - `KsaCompCertBridge.bridge_undef_seq_clight_bigstep_assign_frame`
  - `KsaCompCertBridge.bridge_dangling_else_clight_bigstep`
- **0 / 406 unexpected axioms** across the entire development, and **0** core
  theorems outside `KsaCompCertBridge.v` depend on CompCert `Events` parameters.

## 3. Scope and Modeling Caveats

- **POSIX syscall, kernel, and threading environment assumptions.**
  [rocq/KsaLibcPosix.v](./rocq/KsaLibcPosix.v) formalizes ACSL preconditions,
  postconditions, frame (`assigns`) clauses, and error-code domains against
  POSIX.1-2017 / IEEE Std 1003.1 under an abstract OS kernel, scheduler, signal
  delivery, and IPC model. It does not formalize Linux kernel syscall
  implementations, concurrent C11/POSIX memory-order interleavings beyond
  atomic access width and byte-order CAS encoding, or OS-level race conditions.
- **Subset of `share/libc/` formalized in Rocq vs. 194 files audited.**
  All 194 `.h`/`.c` files (26,443 LoC) in `share/libc/` were audited, yielding
  20 deduplicated live defect groups (#378-#389, #396-#399, #401, #403, #405,
  #407). The Rocq developments ([rocq/KsaLibcCore.v](./rocq/KsaLibcCore.v),
  [rocq/KsaLibcMath.v](./rocq/KsaLibcMath.v),
  [rocq/KsaLibcPosix.v](./rocq/KsaLibcPosix.v)) formally model and prove
  contract soundness, frame safety, and C99/IEEE-754/POSIX semantics for the
  representative library functions and all 20 defect families (`stdio.h`,
  `stdlib.h`, `string.h`, `wchar.h`, `inttypes.h`, `ctype.c`, `argz.h`,
  `__fc_string_axiomatic.h`, `math.h`, `float.h`, `fenv.h`, `stdatomic.h`,
  `__fc_gcc_builtins.h`, `time.h`, `sys/time.h`, `sys/socket.h`, `netdb.h`,
  `unistd.h`, `getopt.h`, `pthread.h`, `signal.h`,
  `sys/{msg,stat,wait,sendfile,resource}.h`, `__fc_select.h`). Unmodeled
  auxiliary declarations in `share/libc/` remain outside the Rocq formalization.
- **AST printer scope limits vs. full GNU C extensions.**
  [rocq/KsaPrintingCore.v](./rocq/KsaPrintingCore.v) and
  [rocq/KsaPrinting.v](./rocq/KsaPrinting.v) prove round-trip and semantic
  preservation for C99 statement/expression printing, dangling-else over loops,
  `TCast` coercions and operator precedence, `If`-goto-next contract
  preservation, inline `Asm` C-octal escape encoding, ghost
  `UnspecifiedSequence` comment boundary safety, and ACSL
  term/predicate/label/attribute parenthesization. Full GNU C extensions
  (statement expressions, arbitrary GCC attributes, `Format` box layout and
  whitespace wrapping, and macro re-expansion) are outside the Rocq model.
- **Kernel analyses and variadic translator abstraction.**
  [rocq/KsaVariadic.v](./rocq/KsaVariadic.v),
  [rocq/KsaAnalysisCore.v](./rocq/KsaAnalysisCore.v), and
  [rocq/KsaAnalysis.v](./rocq/KsaAnalysis.v) formalize the core translation,
  aliasing, offset, graph-fixpoint, exception-lowering, dependency, dataflow,
  dominator, and AST-well-formedness algorithms over pure functional data
  structures. Upstream OCaml mutable hash tables, CIL visitors, and imperatively
  mutated AST nodes are external to Rocq and cross-checked in-process against
  live Frama-C in Part D of [diff/run_diff.sh](./diff/run_diff.sh).
- **Machine model.** CompCert bridge theorems assume LP64 x86_64
  (`sizeof(char) = 1`, `sizeof(int) = 4`, `sizeof(long) = 8`,
  `sizeof(void*) = 8`, two's-complement signed integers, IEEE-754
  binary32/binary64), matching Frama-C's default `x86_64` machdep, with
  explicit big-endian byte-order CAS modeling in `KsaLibcMath.v` and
  `KsaCompCertBridge.v` for `KSA_ATOMIC_01`.

## 4. Extraction and OCaml Runtime

- Gate 4 of [rocq/verify.sh](./rocq/verify.sh) re-extracts
  [rocq/extracted/kernel_stdlib_aux_core_rocq.ml](./rocq/extracted/kernel_stdlib_aux_core_rocq.ml)
  (12,432 LoC) and
  [rocq/extracted/kernel_stdlib_aux_core_rocq.mli](./rocq/extracted/kernel_stdlib_aux_core_rocq.mli)
  (2,357 LoC) from scratch in a temporary build directory and checks
  byte-for-byte equality with the committed files.
- Gate 4 confirms zero occurrences of `Obj.magic`, `assert false`, physical
  equality (`==`), mutable references (`ref`, `:=`, `mutable`), `Rdefinitions`,
  or `Classical` in extracted OCaml.
- Integer arithmetic (`Z`, `positive`, `N`) extracts to Zarith 1.14 via
  [rocq/zarith_shim.ml](./rocq/zarith_shim.ml) (121 LoC), which gate 1 verifies
  is byte-identical to
  [../fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml).
- No float shim (`float_shim.ml` / `float_shim_stubs.c`) is required:
  `KsaCompCertBridge.v` and Flocq real-valued proofs are not extracted, and all
  201 extracted `api_*` functions (114 verified + 87 `_upstream`) operate
  strictly on total algebraic data types, integer IEEE-754 bit patterns, and
  `Zarith_shim.z`.

## 5. Differential Validation TCB

- [diff/run_diff.sh](./diff/run_diff.sh) runs completely offline
  (`--network=none`) inside `framac-dropin-src:local` (Frama-C 35.0~~dev,
  GCC 14.2.0, Clang 19.1.7, OCaml 5.5.2) and writes
  [diff/diff_report.json](./diff/diff_report.json).
- Part A validates ground truth via 4-way byte-identical C99 execution
  ([diff/c99_ksa_oracle.c](./diff/c99_ksa_oracle.c), 49 oracle lines) plus GCC
  ASan+UBSan; Part B confirms 38/38 live defects with paired controls and C99
  execution witnesses ([diff/live/manifest.json](./diff/live/manifest.json));
  Part C checks 60 seeded C99+ACSL programs (seed 42,
  [diff/seeded_programs.py](./diff/seeded_programs.py)) 3-way (C99 oracle /
  extracted OCaml / live Frama-C); Part D invokes Frama-C kernel modules
  directly in-process via `-load-module` (54 cases across 18 families); Part E
  replays all 49 oracle lines, 38 defect witnesses, 17,400 seeded property
  sweep checks (9,050 verified checks, 0 refutations), 24/24 injected mutants
  (100% kill rate), and 201/201 exported `api_*` operations.
- Gate 6 of [rocq/verify.sh](./rocq/verify.sh) cross-checks all 38 `WITNESS`
  entries of [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v) against
  [diff/diff_report.json](./diff/diff_report.json) and records the verification
  summary in [rocq/rocq_report.json](./rocq/rocq_report.json).
