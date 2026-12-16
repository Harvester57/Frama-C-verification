# kernel-stdlib-aux-verified: `KernelStdlibAux_core` (Stage 47)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A bundle of models, one group per area: format specifications as records of width, precision, length modifier and conversion with argument typing rules; a statement type for the printer's brace insertion and type, expression and statement forms for a well-typedness check; and library function contracts as records of predicates over a state type chosen per function. Operations are parsers, printers, classifiers and checks over these types.
>
> **Central types:** `printf_spec` (record, `4` fields, [`KsaVariadic.v`](./rocq/KsaVariadic.v)); `c_stmt` (inductive type, `7` constructors, [`KsaPrintingCore.v`](./rocq/KsaPrintingCore.v)); `fc_stmt` (inductive type, `3` constructors, [`KsaAnalysis.v`](./rocq/KsaAnalysis.v)); `contract_spec` (record, `4` fields, [`KsaBase.v`](./rocq/KsaBase.v)).
>
> **Limits of the model:**
>
> - A library contract is a record of predicates and a zone function over a state type chosen per function, not an annotation syntax tree. (`contract_spec` in [`KsaBase.v`](./rocq/KsaBase.v))
> - The printer's statement type has assignment, break, goto, block, conditional, ghost-else conditional and loop forms, with integers standing for conditions and assigned values. (`c_stmt` in [`KsaPrintingCore.v`](./rocq/KsaPrintingCore.v))
> - The well-typedness model has void, integer and pointer types, expressions with constant, variable, addition and dereference forms, and statements with assignment, sequence and return forms. (`fc_typ` in [`KsaAnalysis.v`](./rocq/KsaAnalysis.v))
> - Variadic argument types are integer, floating-point, pointer and void. (`var_ctype` in [`KsaVariadic.v`](./rocq/KsaVariadic.v))
>
> **Operations:** `116` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `87` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `5` class A1, `20` class B, `89` class C; `2` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `3` of the operations that analyses call received the same arguments in every counted call. Analyses also call `1` function of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-15`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

This stage formally models, and proves in Rocq 9.2 against CompCert 3.18 and
Flocq 4.2.2, the three remaining soundness-critical kernel and standard-library
surfaces of Frama-C 35.0~~dev (Bromine, commit `438c6df4c2`, Docker image
`framac-dropin-src:local`):

1. **Kernel Variadic AST Translator**: `src/kernel/services/ast_transformations/variadic/` (15 files, 2,480 LoC)
2. **Kernel Shared Analyses, AST Invariant Checker & Printers**:
   - `src/kernel/services/analysis/` (6,621 LoC)
   - `src/kernel/services/ast_queries/filecheck.ml` (1,626 LoC)
   - `src/kernel/services/ast_printing/` (6,299 LoC)
   Subtotal: 14,546 LoC
3. **Frama-C ACSL-Annotated Standard Library**: `share/libc/` (194 `.h`/`.c` files, 26,443 LoC)

Total target surface: 43,469 LoC across 232 upstream files.

The extracted OCaml model runs side by side with the live Frama-C kernel and
C99 compilers (`gcc` 14.2.0 / `clang` 19.1.7) in a five-part offline
differential suite.

## Results

- **Proofs:** 413 Theorems and 104 Lemmas (517 proved statements across 13 Rocq
  files, 14,674 LoC), with 0 `Admitted`, 0 section-scoped hypotheses, and 0
  custom axioms. 387 theorems are strictly closed under the global context; 24
  theorems (11 in [KsaLibcMath.v](./rocq/KsaLibcMath.v) and 13 in
  [KsaCompCertBridge.v](./rocq/KsaCompCertBridge.v)) depend only on
  `Stdlib.Reals` axioms imported via Flocq `B2R`/`Rsqrt`/`exp` and CompCert
  `Float`/`Cop`/`Memory`; 2 theorems in
  [KsaCompCertBridge.v](./rocq/KsaCompCertBridge.v) additionally inherit
  upstream CompCert `Events` parameters via `ClightBigstep.exec_stmt` (see
  [TCB_AUDIT.md](./TCB_AUDIT.md)).
- **Extraction:** 203 exported `api_*` operations (116 verified + 87
  `_upstream` faithful models of defective upstream functions), extracted
  cleanly to
  [kernel_stdlib_aux_core_rocq.ml](./rocq/extracted/kernel_stdlib_aux_core_rocq.ml)
  (12,432 LoC) and
  [kernel_stdlib_aux_core_rocq.mli](./rocq/extracted/kernel_stdlib_aux_core_rocq.mli)
  (2,357 LoC) with 0 `Obj.magic`, 0 `assert false`, 0 `==`, 0 mutable refs, 0
  `Rdefinitions`, and 0 `Classical`, using
  [zarith_shim.ml](./rocq/zarith_shim.ml) byte-identical to
  [../fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml).
- **Defects:** 38 confirmed live defect groups across all 6 pillars, all filed
  on GitHub (#378-#415): 6 Variadic (#410-#415), 6 Analysis (#390-#395), 6
  Printing (#400, #402, #404, #406, #408, #409), 8 Libc Core (#396-#399, #401,
  #403, #405, #407), 7 Libc Math/Fenv/Atomic (#378-#384), and 5 Libc POSIX
  (#385-#389).
- **Differential suite** ([diff/run_diff.sh](./diff/run_diff.sh),
  [diff/diff_report.json](./diff/diff_report.json)): 5 / 5 parts offline in
  `framac-dropin-src:local`:
  - Part A: 49-line C99 ground-truth oracle
    ([diff/c99_ksa_oracle.c](./diff/c99_ksa_oracle.c)) 4-way byte-identical
    (`gcc`/`clang` x `-O0`/`-O2`, `-std=c99 -Wall -Wextra -Werror`) and GCC
    ASan+UBSan clean.
  - Part B: 38 / 38 live defects reproduced with paired controls and C99
    execution witnesses ([diff/live/manifest.json](./diff/live/manifest.json)).
  - Part C: 60 seeded C99 + ACSL programs (seed 42,
    [diff/seeded_programs.py](./diff/seeded_programs.py), 10 per family across
    all 6 pillars): 60 / 60 model equals C ground truth, 60 / 60 sanitizers
    clean, 60 / 60 live verdicts equal `_upstream` model, 25 soundness
    disagreements 100% attributed across 9 tracked defects, 0 unexplained
    soundness disagreements.
  - Part D: 54 in-process live Frama-C kernel probe cases across 18 families
    spanning all 6 pillars (`Variadic`, `Undefined_sequence`, `Bit_utils`,
    `Exn_flow`, `Dominators`, `Filecheck`, `Logic_deps`, `Printer`, and parsed
    `share/libc` funspecs): 54 / 54 live equals `_upstream`, verified diverges
    strictly on all 25 defect cases.
  - Part E: Extracted `Kernel_stdlib_aux_core_rocq` harness replaying 49 / 49
    oracle lines (0 disagreements), 38 / 38 defect witnesses, 17,400 property
    sweep checks (9,050 verified checks, 0 refutations of verified operations),
    24 / 24 injected mutants caught (100% kill rate), and 203 / 203 exported
    `api_*` operations covered (100%).

## Rocq Development

| File | Upstream Counterpart | Theorems | Lemmas | LoC |
| --- | --- | ---: | ---: | ---: |
| [KsaBase.v](./rocq/KsaBase.v) | Shared errors, byte ranges, frames, C99 types, contracts, CFG | 13 | 3 | 390 |
| [KsaVariadic.v](./rocq/KsaVariadic.v) | `variadic/` (`format_parser`, `format_typer`, `standard`, `generic`, `translate`) | 70 | 10 | 1,398 |
| [KsaAnalysisCore.v](./rocq/KsaAnalysisCore.v) | `destructors.ml`, `undefined_sequence.ml`, `bit_utils.ml` | 12 | 7 | 775 |
| [KsaAnalysis.v](./rocq/KsaAnalysis.v) | `service_graph.ml`, `exn_flow.ml`, `logic_deps.ml`, `dataflow2`, `dominators`, `filecheck.ml` | 17 | 17 | 1,052 |
| [KsaPrintingCore.v](./rocq/KsaPrintingCore.v) | `cil_printer.ml` (dangling-else, `TCast` coercion/prec, `If`-goto-next) | 10 | 9 | 1,167 |
| [KsaPrinting.v](./rocq/KsaPrinting.v) | `cil_printer.ml` (`Asm` escapes, ghost seq, ACSL/attr round-trip) | 18 | 13 | 1,251 |
| [KsaLibcCore.v](./rocq/KsaLibcCore.v) | `share/libc/` (`string`, `stdio`, `stdlib`, `wchar`, `inttypes`, `ctype`, `argz`) | 20 | 18 | 1,402 |
| [KsaLibcMath.v](./rocq/KsaLibcMath.v) | `share/libc/` (`math`, `float`, `fenv`, `stdatomic`, `__fc_gcc_builtins`) | 52 | 12 | 1,493 |
| [KsaLibcPosix.v](./rocq/KsaLibcPosix.v) | `share/libc/` (`time`, `socket`, `netdb`, `unistd`, `getopt`, `pthread`, `signal`, `sys/*`) | 70 | 8 | 1,341 |
| [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) | Closed refutation and fix proofs for all 38 defects (#378-#415) | 76 | 0 | 1,487 |
| [KsaApi.v](./rocq/KsaApi.v) | Unified 203-operation extracted API (116 verified + 87 `_upstream`) | 26 | 0 | 992 |
| [KsaCompCertBridge.v](./rocq/KsaCompCertBridge.v) | CompCert 3.18 (`Integers`, `Floats`, `Memory`, `Ctypes`, `Cop`, `Clight`) & Flocq 4.2.2 | 29 | 7 | 1,125 |
| [Extract.v](./rocq/Extract.v) | 413 `Print Assumptions` directives + OCaml extraction | 0 | 0 | 801 |
| **Total** | **232 upstream files across 3 pillars (43,469 LoC)** | **413** | **104** | **14,674** |

## Confirmed Live Defects

| Defect ID | Issue | Pillar | Failure Class | Upstream File(s) | Summary |
| --- | --- | --- | --- | --- | --- |
| `KSA_VAR_01` | #410 | Variadic | Soundness | `variadic/format_typer.ml:84-86,121-135`, `standard.ml:644-664,711-727` | `sscanf` scansets, `%4c`, and non-static `char*` get 1-byte `assigns *param0`; `_Float64*` casts to `float*`. |
| `KSA_VAR_02` | #411 | Variadic | Soundness | `variadic/standard.ml:388-396` | `static_string` reads mutable global `char[]` initializers without `const`/non-`volatile` check. |
| `KSA_VAR_03` | #412 | Variadic | Soundness | `variadic/standard.ml:527-540`, `format_parser.ml:215` | Negative `%.*s`/`%.-1s` precision makes `valid_read_nstring` vacuous; `sscanf` unconditionally ensures `\initialized`. |
| `KSA_VAR_04` | #413 | Variadic | Hang/Crash | `variadic/format_parser.ml:134-160,232-242`, `standard.ml:642` | `Buffer.get` infinite loop on wide char `> 255`; `getall` swallows `Invalid_format`; `__int128` fatal crash. |
| `KSA_VAR_05` | #414 | Variadic | Soundness/Crash | `variadic/generic.ml:42-52,63-73` | `translate_va_start` picks last formal instead of `__va_params` before ghost formals. |
| `KSA_VAR_06` | #415 | Variadic | Soundness | `variadic/format_typer.ml:38-96`, `translate.ml:97-116` | `%zd`/`%zi`/`%zn` unsigned `size_t` and `%tu`/`%tx` signed `ptrdiff_t`; stdlib variadic fnptr dead-codes caller. |
| `KSA_ANA_01` | #390 | Analysis | Soundness/Crash | `analysis/destructors.ml:111-113,156-171` | `insert_destructors` steals `Case`/`Default` labels onto `__fc_vla_free` without updating `Switch.cases`. |
| `KSA_ANA_02` | #391 | Analysis | Soundness | `analysis/undefined_sequence.ml:41-49` | `may_overlap_lval` checks only `v.vaddrof`, ignoring field `faddrof` on `&s.x`/`&u.x`. |
| `KSA_ANA_03` | #392 | Analysis | Soundness/Bug | `analysis/bit_utils.ml:478-482,549-572` | `find_offset` ignores bitfield width (dropping volatility) and omits `offset < off_fi` on struct padding. |
| `KSA_ANA_04` | #393 | Analysis | Crash | `analysis/service_graph.ml:208-232,272-281` | Single-pass `update_vertex` violates `edge_invariant` on cyclic 5-function callgraph. |
| `KSA_ANA_05` | #394 | Analysis | Soundness | `analysis/exn_flow.ml:535-541,774-781` | `erase_exn` fails rethrow `Throw(None)` lookup and checks flat `exn_labels` before `catch_all_label`. |
| `KSA_ANA_06` | #395 | Analysis | Soundness/Crash | `analysis/logic_deps.ml:280-570` | `vterm` omits `Tapp` with memory labels, `Pvalid` ignores `free()`, and `while(1){}` crashes `-slice-loop-inv`. |
| `KSA_PRINT_01` | #400 | Printing | Soundness | `ast_printing/cil_printer.ml:1337,1356-1365,1625-1655` | `block_has_dangling_else` ignores `Loop`, silently rebinding outer `else` to inner `if`. |
| `KSA_PRINT_02` | #402 | Printing | Soundness | `ast_printing/cil_printer.ml:353,2687-2692` | `TCast(true)` drops `(real)`/`(integer)` coercions and drops parens via `prec e + 1`. |
| `KSA_PRINT_03` | #404 | Printing | Soundness | `ast_printing/cil_printer.ml:1547-1570` | `If`-goto-next elision silently deletes statement contracts on `goto next;`. |
| `KSA_PRINT_04` | #406 | Printing | Soundness | `ast_printing/cil_printer.ml:1160-1197` | Inline `Asm` uses OCaml `%S` decimal escapes instead of C octal escapes, corrupting `.ascii` bytes. |
| `KSA_PRINT_05` | #408 | Printing | Bug | `ast_printing/cil_printer.ml:1488-1495` | `UnspecifiedSequence` prints `/* sequence */` inside `/*@ ghost ... */`, prematurely closing comment. |
| `KSA_PRINT_06` | #409 | Printing | Bug | `ast_printing/cil_printer.ml:102-104,2314-2818` | `Tunion`/`TUpdate`/`Tcomprehension` parens, digit-leading labels, `TDataCons`/`pand_list` names, `ACons` `~sep:""`. |
| `KSA_LIBC_CORE_01` | #396 | Libc Core | Soundness | `share/libc/__fc_string_axiomatic.h:43-57`, `string.h:78-84,164-170` | `memset`/`memchr` compare signed `char` against uncast `int c` (WP proves `\false` on `0xFF`). |
| `KSA_LIBC_CORE_02` | #397 | Libc Core | Soundness | `share/libc/stdio.h:371-377,402-462` | `ftell`/`fseek`/`fsetpos` unconditional `errno_set` contradicts `errno == 0`; `ungetc` drops `(unsigned char)`; `fgetpos` init. |
| `KSA_LIBC_CORE_03` | #398 | Libc Core | Soundness | `share/libc/__fc_string_axiomatic.h:70-73,284-305`, `string.h:446-645` | `strlen(src) < 0` on non-NUL `valid_read_nstring` triggers `src_is_a_string`, proving `\false` on `stpncpy`/`strncat`. |
| `KSA_LIBC_CORE_04` | #399 | Libc Core | Soundness | `share/libc/stdlib.h:83-422`, `wchar.h:305-778`, `inttypes.h:271-520` | `strto{d,f,ld}`/`wcsto{d,f,ld}` omit `assigns errno`; integer `cannot_convert` omits `*endptr` and forces `EINVAL`. |
| `KSA_LIBC_CORE_05` | #401 | Libc Core | Soundness | `share/libc/stdlib.h:487-1083`, `string.h:405-666`, `stdio.h:697-712` | Missing `assigns` on `*rand48`, `posix_memalign`, `unsetenv`, `mkstemp*`, `strsep`, `ctermid`, `strerror` aliasing. |
| `KSA_LIBC_CORE_06` | #403 | Libc Core | Soundness | `share/libc/wchar.h:602-796`, `argz.h:26-109` | Missing `assigns` on `mbsrtowcs`/`wcsrtombs` (`*src`, `errno`), `wcsxfrm` (`ws1[1..]`), `argz_*`, `argz_extract`. |
| `KSA_LIBC_CORE_07` | #405 | Libc Core | Soundness | `share/libc/string.c:164-170`, `ctype.c:62-64`, `stdio.c:238-462`, `wchar.c:108-332` | C stubs diverge from C99/POSIX (`strcasecmp`, `isblank('\n')`, `__fc_v_scanf` `%%`/`%*d`/`%f` `double*` write). |
| `KSA_LIBC_CORE_08` | #407 | Libc Core | Soundness | `share/libc/inttypes.h:250-257`, `stdio.h:87-118,512-516` | Faulty preconditions reject valid calls (`imaxdiv(0,-1)`, `renameat` checks `olddirfd`, `perror(NULL)` and `__fc_stdout`). |
| `KSA_MATH_01` | #378 | Libc Math | Soundness | `share/libc/math.h:895,922,949` | `frexp`/`frexpf`/`frexpl` omit `\abs` in `bounded_result` (`0.5 <= \result < 1.0`), proving `\false` on negative input. |
| `KSA_MATH_02` | #379 | Libc Math | Soundness | `share/libc/math.h:1950-1981` | `fmod`/`fmodf` overlapping `domain_error` and `nan_argument` behaviors derive `\false` on `(NaN, 0.0)`/`(+Inf, NaN)`. |
| `KSA_MATH_03` | #380 | Libc Math | Soundness | `share/libc/math.h:1510,1539` | `sqrt`/`sqrtf` equate IEEE-754 `\result` to exact real `sqrt(x)`, proving `\false` on rounded `sqrtf(2.0f)`. |
| `KSA_MATH_04` | #381 | Libc Math | Soundness | `share/libc/math.h:392-418,820-824,1485-1489` | `atan2*` omit `errno`; `expf` proves `errno == 0` on `ERANGE`; `powf` checks `\is_finite` in `double`. |
| `KSA_MATH_05` | #382 | Libc Math | Soundness | `share/libc/math.c:44-55`, `float.h:26,58-85` | `__finite(double)` uses float mask `0x7F80 >> 7`; `FLT64_MANT_DIG == 64`; `FLT_MAX` lacks `F` suffix. |
| `KSA_FENV_01` | #383 | Libc Math | Soundness | `share/libc/fenv.h:78-145`, `fenv.c:20-56` | `fesetenv(FE_DFL_ENV)` derefs `-1`; `feraiseexcept` omits `__fc_fenv_state`; `fetestexcept(0)` ignores `excepts`. |
| `KSA_ATOMIC_01` | #384 | Libc Math | Soundness | `share/libc/stdatomic.h:111-359`, `stdatomic.c:32-108`, `__fc_gcc_builtins.h:718` | `atomic_load` unsigned return; `atomic_store` `sizeof(obj)` and double-eval; `atomic_flag` drops `*object`; BE CAS; typo. |
| `KSA_POSIX_01` | #385 | Libc POSIX | Soundness | `share/libc/time.h`, `sys/time.h` | `strftime(buf,0,...)` derives `\false`; `clock_gettime` returns `EINVAL`; `timegm` pre-1970 and `errno`; `ctime_r` 1 byte; `tzset`; `setitimer` NULL. |
| `KSA_POSIX_02` | #386 | Libc POSIX | Soundness | `share/libc/sys/socket.h`, `netdb.h/c` | `recvmsg` bounds `msg_iovlen`; `accept` omits `*addrlen`; `getsockname` truncation; `recv` `MSG_TRUNC`; `getaddrinfo` omits `EAI_NONAME`. |
| `KSA_POSIX_03` | #387 | Libc POSIX | Soundness | `share/libc/unistd.h/c`, `getopt.h` | `dup` `\result >= fildes`; `getgroups` omits `grouplist`; `getopt` `*optarg`; `getopt_long` `*longind` and `const` `admit \valid`. |
| `KSA_POSIX_04` | #388 | Libc POSIX | Soundness | `share/libc/pthread.h`, `signal.h:284` | `pthread_cond_wait` `\result == 0` and omits assigns; `pthread_mutex_lock` omits `EOWNERDEAD`; `pthread_once` callback; `pthread_sigmask` `-1`. |
| `KSA_POSIX_05` | #389 | Libc POSIX | Soundness | `share/libc/sys/{msg,stat,wait,sendfile,resource}.h`, `__fc_select.h` | `msgrcv` omits `mtype`; `utimensat` omits `errno`; `waitpid` `WNOHANG`; `sendfile` NULL; `pselect`/`setrlimit` `const` assigns. |

Every defect has live reproducers and paired controls in
[diff/live/](./diff/live/) indexed by
[diff/live/manifest.json](./diff/live/manifest.json), and closed
`refute_buggy_*` / `fixed_*_satisfies_spec` theorems in
[NegativeWitnesses.v](./rocq/NegativeWitnesses.v). See also
[../docs/PLAN_KERNEL_STDLIB_AUX_VERIFIED.md](../docs/PLAN_KERNEL_STDLIB_AUX_VERIFIED.md).

## Running Offline

Do not use `-v` bind mounts on Windows OneDrive. Copy sources into a writable
container path via `docker create --network=none` and `docker cp`.

### Rocq 6-Gate Verification

```sh
docker build -t kernel-stdlib-aux-rocq:local -f kernel-stdlib-aux-verified/docker/Dockerfile.rocq kernel-stdlib-aux-verified/docker
docker create --network=none --name ksa-verify kernel-stdlib-aux-rocq:local bash -lc \
  "mkdir -p /tmp/work/kernel-stdlib-aux-verified/diff /tmp/work/fval-verified/rocq && \
   cp -r /tmp/in_rocq /tmp/work/kernel-stdlib-aux-verified/rocq && \
   cp /tmp/in_diff/diff_report.json /tmp/work/kernel-stdlib-aux-verified/diff/diff_report.json && \
   cp /tmp/in_shim/zarith_shim.ml /tmp/work/fval-verified/rocq/zarith_shim.ml && \
   cd /tmp/work/kernel-stdlib-aux-verified/rocq && bash verify.sh"
docker cp kernel-stdlib-aux-verified/rocq ksa-verify:/tmp/in_rocq
docker cp kernel-stdlib-aux-verified/diff ksa-verify:/tmp/in_diff
docker cp fval-verified/rocq ksa-verify:/tmp/in_shim
docker start -a ksa-verify
docker rm -f ksa-verify
```

### 5-Part Differential Suite

Run [diff/run_diff.sh](./diff/run_diff.sh) offline inside
`framac-dropin-src:local` via `docker create --network=none` + `docker cp`,
writing [diff/diff_report.json](./diff/diff_report.json).

### Host QA

```sh
python -m pytest kernel-stdlib-aux-verified/tests -n 0
python -m ruff check kernel-stdlib-aux-verified
python -m ruff format --check kernel-stdlib-aux-verified
python -m mypy kernel-stdlib-aux-verified/tests kernel-stdlib-aux-verified/diff
```
