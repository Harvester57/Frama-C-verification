# Stage 47 Verification Plan: KernelStdlibAux_core

## Scope and Target Surface

Stage 47 (`KernelStdlibAux_core` in [kernel-stdlib-aux-verified/](../kernel-stdlib-aux-verified/)) covers the three remaining soundness-critical Frama-C `35.0~~dev` (Bromine, commit `438c6df4c2` in `framac-dropin-src:local`) surfaces outside the original 46-stage scope:

1. **Kernel Variadic AST Translator** (`src/kernel/services/ast_transformations/variadic/`, 15 files, 2,480 LoC)
2. **Kernel Shared Analyses, AST Invariant Checker & Printers** (`src/kernel/services/analysis/` 6,621 LoC + `src/kernel/services/ast_queries/filecheck.ml` 1,626 LoC + `src/kernel/services/ast_printing/` 6,299 LoC = 14,546 LoC)
3. **Frama-C ACSL-Annotated Standard Library** (`share/libc/`, 194 `.h`/`.c` files, 26,443 LoC)

Total target surface: 43,469 LoC across 232 upstream files.

## Track B Formal Stack & Module Layout

- Unified Track B stack: `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, OCaml `5.5.2`, `zarith.1.14`.
- Byte-identical [Dockerfile.rocq](../kernel-stdlib-aux-verified/docker/Dockerfile.rocq) pre-`LABEL` layers with [parser-verified/docker/Dockerfile.rocq](../parser-verified/docker/Dockerfile.rocq) and byte-identical [zarith_shim.ml](../kernel-stdlib-aux-verified/rocq/zarith_shim.ml) with [fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml) (no float shims required because all 201 extracted `api_*` operations operate strictly on total algebraic data types, integer bit patterns, and `Zarith_shim.z`).
- Modular Rocq files (13 `.v` files, every file `<= 1,500` LoC, zero `Admitted`, zero custom axioms, 100% `Print Assumptions` coverage):
  - [KsaBase.v](../kernel-stdlib-aux-verified/rocq/KsaBase.v): Shared error/result types, byte-range zones, frame soundness, C99 type descriptors, ACSL contract soundness framework, and CFG primitives.
  - [KsaVariadic.v](../kernel-stdlib-aux-verified/rocq/KsaVariadic.v): Variadic format parsing, scanf/printf contract synthesis, `va_start` formal resolution, signedness/length modifiers, and function-pointer compatibility.
  - [KsaAnalysisCore.v](../kernel-stdlib-aux-verified/rocq/KsaAnalysisCore.v): `destructors` VLA switch-label preservation, `undefined_sequence` aliasing (`vaddrof`/`faddrof`), and `bit_utils` bitfield volatility & struct padding.
  - [KsaAnalysis.v](../kernel-stdlib-aux-verified/rocq/KsaAnalysis.v): `service_graph` fixpoint edge invariant, `exn_flow` catch/rethrow scoping, `logic_deps` read-zone completeness, and `dataflow2`/`dominators`/`filecheck` soundness.
  - [KsaPrintingCore.v](../kernel-stdlib-aux-verified/rocq/KsaPrintingCore.v): C and ACSL printer round-trip preservation for dangling-else over loops, `TCast` coercion & precedence, and `If`-goto-next contract preservation.
  - [KsaPrinting.v](../kernel-stdlib-aux-verified/rocq/KsaPrinting.v): Inline `Asm` C-escape printing, ghost comment safety, ACSL term/label/attribute parenthesization, expression precedence round-trip, and literal/scope preservation.
  - [KsaLibcCore.v](../kernel-stdlib-aux-verified/rocq/KsaLibcCore.v): Core C99 `stdio.h`, `stdlib.h`, `string.h`, `wchar.h`, `inttypes.h`, `ctype.c`, `argz.h`, and `__fc_string_axiomatic.h` contract soundness.
  - [KsaLibcMath.v](../kernel-stdlib-aux-verified/rocq/KsaLibcMath.v): Flocq 4.2.2 IEEE-754 binary32/binary64 soundness for `math.h`, `float.h`, `fenv.h`, `stdatomic.h`, and `__fc_gcc_builtins.h`.
  - [KsaLibcPosix.v](../kernel-stdlib-aux-verified/rocq/KsaLibcPosix.v): POSIX `time.h`, `sys/socket.h`, `netdb.h`, `unistd.h`, `getopt.h`, `pthread.h`, `signal.h`, and `sys/{msg,stat,wait,sendfile,resource}.h` + `__fc_select.h` contract soundness.
  - [NegativeWitnesses.v](../kernel-stdlib-aux-verified/rocq/NegativeWitnesses.v): Closed `refute_buggy_*` and universally quantified `fixed_*_satisfies_spec` theorem pairs for all 38 confirmed live defects.
  - [KsaApi.v](../kernel-stdlib-aux-verified/rocq/KsaApi.v): Unified flat `api_*` verified + `_upstream` extraction surface.
  - [KsaCompCertBridge.v](../kernel-stdlib-aux-verified/rocq/KsaCompCertBridge.v): Direct upstream CompCert 3.18 + Flocq 4.2.2 semantic bridges spanning all three pillars.
  - [Extract.v](../kernel-stdlib-aux-verified/rocq/Extract.v): 100% theorem `Print Assumptions` audit and OCaml extraction to [kernel_stdlib_aux_core_rocq.ml](../kernel-stdlib-aux-verified/rocq/extracted/kernel_stdlib_aux_core_rocq.ml) and [kernel_stdlib_aux_core_rocq.mli](../kernel-stdlib-aux-verified/rocq/extracted/kernel_stdlib_aux_core_rocq.mli).

## Confirmed Live Defect Catalogue (38 Deduplicated GitHub Issues: #378-#415)

| Pillar | Issue | Defect ID | Upstream Location | Failure Class | Summary |
|---|---|---|---|---|---|
| Variadic | #410 | `KSA-VAR-01` | `variadic/format_typer.ml:84-86,121-135`, `standard.ml:644-664,711-727` | Soundness | `sscanf` scansets/`%4c`/non-static `char*` get 1-byte `assigns *param0`; `_Float64*` casts to `float*` |
| Variadic | #411 | `KSA-VAR-02` | `variadic/standard.ml:388-396` | Soundness | `static_string` reads mutable global `char[]` initializers without `const`/non-`volatile` check |
| Variadic | #412 | `KSA-VAR-03` | `variadic/standard.ml:527-540`, `format_parser.ml:215` | Soundness | Negative `%.*s`/`%.-1s` precision vacuous `valid_read_nstring`; `sscanf` unconditionally ensures `\initialized` |
| Variadic | #413 | `KSA-VAR-04` | `variadic/format_parser.ml:134-160,232-242`, `standard.ml:642` | Hang/Crash | `Buffer.get` infinite loop on wide char `> 255`; `getall` swallows `Invalid_format`; `__int128` fatal crash |
| Variadic | #414 | `KSA-VAR-05` | `variadic/generic.ml:42-52,63-73` | Soundness/Crash | `translate_va_start` picks last formal instead of `__va_params` before ghost formals |
| Variadic | #415 | `KSA-VAR-06` | `variadic/format_typer.ml:38-96`, `translate.ml:97-116` | Soundness | `%zd`/`%zi`/`%zn` unsigned `size_t` & `%tu`/`%tx` signed `ptrdiff_t`; stdlib variadic fnptr dead-codes caller |
| Analysis | #390 | `KSA-ANA-01` | `analysis/destructors.ml:111-113,156-171` | Soundness/Crash | `insert_destructors` steals `Case`/`Default` labels onto `__fc_vla_free` without updating `Switch.cases` |
| Analysis | #391 | `KSA-ANA-02` | `analysis/undefined_sequence.ml:41-49` | Soundness | `may_overlap_lval` checks only `v.vaddrof`, ignoring field `faddrof` on `&s.x`/`&u.x` |
| Analysis | #392 | `KSA-ANA-03` | `analysis/bit_utils.ml:478-482,549-572` | Soundness/Bug | `find_offset` ignores bitfield width (drops volatility) and omits `offset < off_fi` on padding |
| Analysis | #393 | `KSA-ANA-04` | `analysis/service_graph.ml:208-232,272-281` | Crash | Single-pass `update_vertex` violates `edge_invariant` on 5-function cyclic callgraph |
| Analysis | #394 | `KSA-ANA-05` | `analysis/exn_flow.ml:535-541,774-781` | Soundness | `erase_exn` fails rethrow `Throw(None)` lookup and checks flat `exn_labels` before `catch_all_label` |
| Analysis | #395 | `KSA-ANA-06` | `analysis/logic_deps.ml:280-570` | Soundness/Crash | `vterm` omits `Tapp` with memory labels, `Pvalid` ignores `free()`, `while(1){}` crashes `-slice-loop-inv` |
| Printing | #400 | `KSA-PRINT-01` | `ast_printing/cil_printer.ml:1337,1356-1365,1625-1655` | Soundness | `block_has_dangling_else` ignores `Loop`, silently rebinding outer `else` to inner `if` |
| Printing | #402 | `KSA-PRINT-02` | `ast_printing/cil_printer.ml:353,2687-2692` | Soundness | `TCast(true)` drops `(real)`/`(integer)` coercions and drops parens via `prec e + 1` |
| Printing | #404 | `KSA-PRINT-03` | `ast_printing/cil_printer.ml:1547-1570` | Soundness | `If`-goto-next elision silently deletes statement contracts on `goto next;` |
| Printing | #406 | `KSA-PRINT-04` | `ast_printing/cil_printer.ml:1160-1197` | Soundness | Inline `Asm` uses OCaml `%S` decimal escapes instead of C escapes, corrupting `.ascii` bytes |
| Printing | #408 | `KSA-PRINT-05` | `ast_printing/cil_printer.ml:1488-1495` | Bug | `UnspecifiedSequence` prints `/* sequence */` inside `/*@ ghost ... */`, prematurely closing comment |
| Printing | #409 | `KSA-PRINT-06` | `ast_printing/cil_printer.ml:102-104,2314-2818` | Bug | `Tunion`/`TUpdate`/`Tcomprehension` parens, digit-leading labels, `TDataCons`/`pand_list` names, `ACons` `~sep:""` |
| Libc Core | #396 | `KSA-LIBC-CORE-01` | `share/libc/__fc_string_axiomatic.h:43-57`, `string.h:78-84,164-170` | Soundness | `memset`/`memchr` compare signed `char` against uncast `int c` (WP proves `\false` on `0xFF`) |
| Libc Core | #397 | `KSA-LIBC-CORE-02` | `share/libc/stdio.h:371-377,402-462` | Soundness | `ftell`/`fseek`/`fsetpos` unconditional `errno_set` contradicts `errno == 0`; `ungetc` drops `(unsigned char)`; `fgetpos` init |
| Libc Core | #398 | `KSA-LIBC-CORE-03` | `share/libc/__fc_string_axiomatic.h:70-73,284-305`, `string.h:446-645` | Soundness | `strlen(src) < 0` on non-NUL `valid_read_nstring` triggers `src_is_a_string`, proving `\false` on `stpncpy`/`strncat` |
| Libc Core | #399 | `KSA-LIBC-CORE-04` | `share/libc/stdlib.h:83-422`, `wchar.h:305-778`, `inttypes.h:271-520` | Soundness | `strto{d,f,ld}`/`wcsto{d,f,ld}` omit `assigns errno`; integer `cannot_convert` omits `*endptr` and forces `EINVAL` |
| Libc Core | #401 | `KSA-LIBC-CORE-05` | `share/libc/stdlib.h:487-1083`, `string.h:405-666`, `stdio.h:697-712` | Soundness | Missing `assigns` on `*rand48`, `posix_memalign`, `unsetenv`, `mkstemp*`, `strsep`, `ctermid`, `strerror` aliasing |
| Libc Core | #403 | `KSA-LIBC-CORE-06` | `share/libc/wchar.h:602-796`, `argz.h:26-109` | Soundness | Missing `assigns` on `mbsrtowcs`/`wcsrtombs` (`*src`,`errno`), `wcsxfrm` (`ws1[1..]`), `argz_*`, `argz_extract` |
| Libc Core | #405 | `KSA-LIBC-CORE-07` | `share/libc/string.c:164-170`, `ctype.c:62-64`, `stdio.c:238-462`, `wchar.c:108-332` | Soundness | C stubs diverge from C99/POSIX (`strcasecmp`, `isblank('\n')`, `__fc_v_scanf` `%%`/`%*d`/`%f` `double*` write) |
| Libc Core | #407 | `KSA-LIBC-CORE-08` | `share/libc/inttypes.h:250-257`, `stdio.h:87-118,512-516` | Soundness | Faulty preconditions reject valid calls (`imaxdiv(0,-1)`, `renameat` checks `olddirfd`, `perror(NULL)` & `__fc_stdout`) |
| Libc Math | #378 | `KSA-MATH-01` | `share/libc/math.h:895,922,949` | Soundness | `frexp`/`frexpf`/`frexpl` omit `\abs` in `bounded_result` (`0.5 <= \result < 1.0`), proving `\false` on negative input |
| Libc Math | #379 | `KSA-MATH-02` | `share/libc/math.h:1950-1981` | Soundness | `fmod`/`fmodf` overlapping `domain_error` and `nan_argument` behaviors derive `\false` on `(NaN, 0.0)`/`(+Inf, NaN)` |
| Libc Math | #380 | `KSA-MATH-03` | `share/libc/math.h:1510,1539` | Soundness | `sqrt`/`sqrtf` equate IEEE-754 `\result` to exact real `sqrt(x)`, proving `\false` on rounded `sqrtf(2.0f)` |
| Libc Math | #381 | `KSA-MATH-04` | `share/libc/math.h:392-418,820-824,1485-1489` | Soundness | `atan2*` omit `errno`; `expf` proves `errno == 0` on `ERANGE`; `powf` checks `\is_finite` in `double` |
| Libc Math | #382 | `KSA-MATH-05` | `share/libc/math.c:44-55`, `float.h:26,58-85` | Soundness | `__finite(double)` uses float mask `0x7F80 >> 7`; `FLT64_MANT_DIG == 64`; `FLT_MAX` lacks `F` suffix |
| Libc Math | #383 | `KSA-FENV-01` | `share/libc/fenv.h:78-145`, `fenv.c:20-56` | Soundness | `fesetenv(FE_DFL_ENV)` derefs `-1`; `feraiseexcept` omits `__fc_fenv_state`; `fetestexcept(0)` ignores `excepts` |
| Libc Math | #384 | `KSA-ATOMIC-01` | `share/libc/stdatomic.h:111-359`, `stdatomic.c:32-108`, `__fc_gcc_builtins.h:718` | Soundness | `atomic_load` unsigned return; `atomic_store` `sizeof(obj)` & double-eval; `atomic_flag` drops `*object`; BE CAS; typo |
| Libc POSIX | #385 | `KSA-POSIX-01` | `share/libc/time.h`, `sys/time.h` | Soundness | `strftime(buf,0,...)` derives `\false`; `clock_gettime` returns `EINVAL`; `timegm` pre-1970 & `errno`; `ctime_r` 1 byte; `tzset`; `setitimer` NULL |
| Libc POSIX | #386 | `KSA-POSIX-02` | `share/libc/sys/socket.h`, `netdb.h/c` | Soundness | `recvmsg` bounds `msg_iovlen`; `accept` omits `*addrlen`; `getsockname` truncation; `recv` `MSG_TRUNC`; `getaddrinfo` omits `EAI_NONAME` |
| Libc POSIX | #387 | `KSA-POSIX-03` | `share/libc/unistd.h/c`, `getopt.h` | Soundness | `dup` `\result >= fildes`; `getgroups` omits `grouplist`; `getopt` `*optarg`; `getopt_long` `*longind` & `const` `admit \valid` |
| Libc POSIX | #388 | `KSA-POSIX-04` | `share/libc/pthread.h`, `signal.h:284` | Soundness | `pthread_cond_wait` `\result == 0` & omits assigns; `pthread_mutex_lock` omits `EOWNERDEAD`; `pthread_once` callback; `pthread_sigmask` `-1` |
| Libc POSIX | #389 | `KSA-POSIX-05` | `share/libc/sys/{msg,stat,wait,sendfile,resource}.h`, `__fc_select.h` | Soundness | `msgrcv` omits `mtype`; `utimensat` omits `errno`; `waitpid` `WNOHANG`; `sendfile` NULL; `pselect`/`setrlimit` `const` assigns |

## Offline Verification & Differential Strategy

- **6-Gate Rocq Pipeline ([rocq/verify.sh](../kernel-stdlib-aux-verified/rocq/verify.sh))**: Source hygiene, clean offline Dune build, 100% theorem `Print Assumptions` 3-class audit, fresh extraction byte-parity and unsafe-construct audit, OCaml `KERNEL_STDLIB_AUX_CORE` signature & smoke check, and negative-witness catalogue vs [diff/diff_report.json](../kernel-stdlib-aux-verified/diff/diff_report.json) report generation ([rocq/rocq_report.json](../kernel-stdlib-aux-verified/rocq/rocq_report.json)).
- **5-Part Differential Pipeline ([diff/run_diff.sh](../kernel-stdlib-aux-verified/diff/run_diff.sh))**:
  - Part A: UB-free C99 ground-truth oracle ([c99_ksa_oracle.c](../kernel-stdlib-aux-verified/diff/c99_ksa_oracle.c)) 4-way byte-identical (`gcc`/`clang` x `-O0`/`-O2`, `-std=c99 -Wall -Wextra -Werror`) + GCC ASan/UBSan clean.
  - Part B: All 38 live defects reproduced with paired controls and C99 execution witnesses in [diff/live/](../kernel-stdlib-aux-verified/diff/live/manifest.json).
  - Part C: 60 seeded C99+ACSL programs (`seed=42`, [seeded_programs.py](../kernel-stdlib-aux-verified/diff/seeded_programs.py)) across all 6 families, comparing 4-way C99 ground truth + ASan/UBSan vs live Frama-C vs extracted verified/`_upstream` models.
  - Part D: In-process OCaml probe ([diff_probe_upstream.ml](../kernel-stdlib-aux-verified/diff/diff_probe_upstream.ml)) loaded into live Frama-C kernel probing `Variadic`, `Undefined_sequence`, `Bit_utils`, `Exn_flow`, `Dominators`, `Filecheck`, `Logic_deps`, `Printer`, and parsed `share/libc` funspecs (54 cases across 18 families).
  - Part E: Native OCaml harness ([diff_probe_extracted.ml](../kernel-stdlib-aux-verified/diff/diff_probe_extracted.ml)) over extracted `Kernel_stdlib_aux_core_rocq`: Part A oracle replay (49/49), 100% defect model witnesses (38/38), 17,400 seeded property checks (9,050 verified, 0 verified refutations), 24/24 injected mutants (100% kill rate), and 201/201 `api_*` coverage.
- **Phase 4 Mandatory Red-Team Gate**: Two independent adversarial auditors (`redteam-formal` and `redteam-differential`) must both post explicit `PASS` with 0 unresolved HIGH or MEDIUM findings.
