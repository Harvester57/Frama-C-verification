# Trusted Computing Base Audit: Unified Drop-In v6 Layer

This audit documents the trusted computing base (TCB), verified-core call-site routing, `share/libc/` specification/stub theorem correspondences, file boundaries, and candid limitations of `dropin-integration/v6_patch/`, which wires Stage 48 (`KernelStdlibAux_core`, from [`../../kernel-stdlib-aux-verified/README.md`](../../kernel-stdlib-aux-verified/README.md)) into Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) cleanly on top of [`../kernel_patch/`](../kernel_patch/verified-kernel.patch), [`../engine_patch/`](../engine_patch/README.md), [`../non_eva_patch/`](../non_eva_patch/README.md), [`../v4_patch/`](../v4_patch/README.md), and [`../v5_patch/`](../v5_patch/README.md) to form a single **29-core unified Frama-C build**.

## 1. Rocq-Verified Core Linked in `frama-c.verified_v6_cores`

One extracted OCaml core (`kernel_stdlib_aux_core_rocq.ml{,i}`) and one byte-identical `zarith_shim.ml` (copied read-only from [`../../fval-verified/rocq/zarith_shim.ml`](../../fval-verified/rocq/zarith_shim.ml)) are installed into `src/verified_v6_cores/` by [`./apply_v6_patch.sh`](./apply_v6_patch.sh) and compiled as `(public_name frama-c.verified_v6_cores)` ([`./verified_v6_cores.dune`](./verified_v6_cores.dune)), re-exported through `frama-c.fclib` via [`./patches/lib_reexport.patch`](./patches/lib_reexport.patch). Because `src/kernel/dune` opens `Fclib` and depends on `frama-c.fclib`, all kernel modules access `Frama_c_verified_v6_cores.Kernel_stdlib_aux_core_rocq` with zero edits to `src/kernel/dune`. `kernel_stdlib_aux_core_rocq` does not reference `Float_shim`, introducing zero C stubs and zero linker symbol collisions with `frama-c.verified_cores`.

| Stage | Extracted module | Issues fixed | Proved statements | Exported ops | `Admitted` |
| :--- | :--- | :--- | ---: | ---: | ---: |
| [`../../kernel-stdlib-aux-verified/`](../../kernel-stdlib-aux-verified/README.md) | `kernel_stdlib_aux_core_rocq` | 38 (`#378`--`#415`) | 510 (`406` theorems + `104` lemmas) | 201 (`114` verified + `87` upstream mirrors) | 0 |

The extracted module is audited for zero `Admitted`, zero custom axioms (`Print Assumptions` closed across all 406 theorems), zero `Obj.magic`, zero `assert false`, zero physical equality (`==`), and zero mutable references.

## 2. Pairwise File-Disjoint Sub-Patches & Footprint

`dropin-integration/v6_patch/` is composed of five strictly pairwise file-disjoint sub-patches with **0 internal overlap**, **0 overlap** with `kernel_patch`, `engine_patch`, `non_eva_patch`, `v4_patch`, or `v5_patch` outside the single sequentially layered `src/lib/dune`, and **0 touches** of `src/lib/utils/hptmap*`, `src/lib/utils/hptset*`, or `plugins/eva/src/`:

<!-- BEGIN GENERATED: hooks-1 (python tools/ledger/render_docs.py) -->
| Sub-patch | Upstream surface | Files | Delta | Routed Rocq entrypoints / theorem pairs |
| :--- | :--- | ---: | :--- | :--- |
| [`./patches/lib_reexport.patch`](./patches/lib_reexport.patch) | `src/lib/dune` | 1 | `+1/-1` | Re-exports `frama-c.verified_v6_cores` from `frama-c.fclib` |
| [`./patches/variadic.patch`](./patches/variadic.patch) | `src/kernel/services/ast_transformations/variadic/*` | 5 | `+412/-116` | 10 `Kernel_stdlib_aux_core_rocq.api_var_*` entrypoints + `vPAR_ID` (`#410`--`#415`) |
| [`./patches/analysis.patch`](./patches/analysis.patch) | `src/kernel/services/analysis/*` | 6 | `+458/-111` | 8 `Kernel_stdlib_aux_core_rocq` entrypoints (`#390`--`#395`) |
| [`./patches/printing.patch`](./patches/printing.patch) | `src/kernel/services/ast_printing/cil_printer.ml` | 1 | `+195/-43` | 9 `Kernel_stdlib_aux_core_rocq.api_*` entrypoints (`#400`, `#402`, `#404`, `#406`, `#408`, `#409`) |
| [`./patches/libc.patch`](./patches/libc.patch) | `share/libc/*` | 35 | `+589/-251` | 20 `share/libc/` defect groups (`#378`--`#389`, `#396`--`#399`, `#401`, `#403`, `#405`, `#407`), mapped 1-to-1 to 20 Rocq theorem pairs |
| **Total** | **5 pairwise disjoint sub-patches** | **48** | **`+1,655/-522`** | **27 distinct Rocq OCaml entrypoints + 20 `share/libc/` theorem pairs** |
<!-- END GENERATED: hooks-1 -->

## 3. Patched OCaml Hook -> Extracted `Kernel_stdlib_aux_core_rocq` Symbol Mapping

Every OCaml defect fix in `variadic.patch`, `analysis.patch`, and `printing.patch` routes its core decision through extracted symbols in `Frama_c_verified_v6_cores.Kernel_stdlib_aux_core_rocq` (aliased as `Ksa` locally in each patched module):

### 3.1 Variadic Translation (`./patches/variadic.patch`, `#410`--`#415`)

<!-- BEGIN GENERATED: hooks-2 (python tools/ledger/render_docs.py) -->
| Issue | Defect ID | Upstream file & hook | Extracted `Kernel_stdlib_aux_core_rocq` symbol(s) | Rocq theorem pair ([`NegativeWitnesses.v`](../../kernel-stdlib-aux-verified/rocq/NegativeWitnesses.v)) |
| :--- | :--- | :--- | :--- | :--- |
| `#410` | `KSA_VAR_01` | `format_typer.ml` (`type_s_format`, new `ksa_lm_of`, `ksa_s_conv_of`; the f64 conversion) & `standard.ml` (`infer_format_from_args`, new `ksa_vctype_of`) | `api_var_scanf_arg_dir`, `api_var_infer_scanf_spec` | `refute_buggy_ksa_var_01_scanf_assigns` / `fixed_ksa_var_01_scanf_assigns_satisfies_spec` |
| `#411` | `KSA_VAR_02` | `standard.ml` (`static_string`) | `api_var_static_string` | `refute_buggy_ksa_var_02_static_string` / `fixed_ksa_var_02_static_string_satisfies_spec` |
| `#412` | `KSA_VAR_03` | `format_parser.ml` (`parse_precision`); symbolic ACSL realization in `standard.ml` (`build_specialized_fun`, `format_fun_call`: %.*s and %.Ns, scanf return-guarded \initialized with the C99 7.19.6.2p12 %n exclusion) | `api_var_parse_precision_literal` (plus audited symbolic ACSL realization of `printf_s_precond` / `scanf_ensures_init_b`; see Section 5) | `refute_buggy_ksa_var_03_neg_prec_scanf_init` / `fixed_ksa_var_03_neg_prec_scanf_init_satisfies_spec` |
| `#413` | `KSA_VAR_04` | `format_parser.ml` (`parse_brackets_interior`, new `to_bstring_from`, `advance_by`) & `standard.ml` (`format_of_ikind`) | `api_var_buffer_get`, `api_var_parse_scanset`, `api_var_format_of_ikind` | `refute_buggy_ksa_var_04_buffer_scanset_int128` / `fixed_ksa_var_04_buffer_scanset_int128_satisfies_spec` |
| `#414` | `KSA_VAR_05` | `generic.ml` (`translate_va_builtin`: va_start non-ghost parameter resolution, collision-free vPAR_ID negative indices and direct index unpacking) | `api_var_va_start_find_vpar`, `vPAR_ID` | `refute_buggy_ksa_var_05_va_start_ghost` / `fixed_ksa_var_05_va_start_ghost_satisfies_spec` |
| `#415` | `KSA_VAR_06` | `format_typer.ml` (`type_int_specifier`: signedness from the returned integer kind) & `variadic/translate.ml` (`translate_variadics`: variadic function pointer check) | `api_var_type_int_lm`, `api_var_funptr_compat` | `refute_buggy_ksa_var_06_lm_sign_funptr` / `fixed_ksa_var_06_lm_sign_funptr_satisfies_spec` |
<!-- END GENERATED: hooks-2 -->

### 3.2 Kernel Analysis Services (`./patches/analysis.patch`, `#390`--`#395`)

<!-- BEGIN GENERATED: hooks-3 (python tools/ledger/render_docs.py) -->
| Issue | Defect ID | Upstream file & hook | Extracted `Kernel_stdlib_aux_core_rocq` symbol(s) | Rocq theorem pair ([`NegativeWitnesses.v`](../../kernel-stdlib-aux-verified/rocq/NegativeWitnesses.v)) |
| :--- | :--- | :--- | :--- | :--- |
| `#390` | `KSA_ANA_01` | `destructors.ml` (`update_switch` case target remapping) | `api_ana_expand_destructors` | `refute_buggy_ksa_ana_01_destructor_switch` / `fixed_ksa_ana_01_destructor_switch_satisfies_spec` |
| `#391` | `KSA_ANA_02` | `undefined_sequence.ml` (`check_sequences`, its local `may_overlap_lval`; field `faddrof` / lval overlap) | `api_ana_may_overlap_lval` | `refute_buggy_ksa_ana_02_undef_seq_faddrof` / `fixed_ksa_ana_02_undef_seq_faddrof_satisfies_spec` |
| `#392` | `KSA_ANA_03` | `bit_utils.ml` (`find_offset` / volatile bit-field guard) | `api_ana_find_offset` | `refute_buggy_ksa_ana_03_bit_utils_offset` / `fixed_ksa_ana_03_bit_utils_offset_satisfies_spec` |
| `#393` | `KSA_ANA_04` | `service_graph.ml` (`compute` root propagation fixpoint) | `service_graph_compute_verified` | `refute_buggy_ksa_ana_04_service_graph_fixpoint` / `fixed_ksa_ana_04_service_graph_fixpoint_satisfies_spec` |
| `#394` | `KSA_ANA_05` | `exn_flow.ml` (`jumps_to_handler`, `jumps_to_rethrow`, `TryCatch`) | `api_ana_exn_dispatch`, `lBL_RET` | `refute_buggy_ksa_ana_05_exn_flow_dispatch` / `fixed_ksa_ana_05_exn_flow_dispatch_satisfies_spec` |
| `#395` | `KSA_ANA_06` | `logic_deps.ml` (`populate_zone`: `change_label_to_post`, `change_label_to_pre`, `vpredicate_node`, `vterm` `Tapp` deps; new `loop_annot_target` used by `get_from_stmt_annots`, `from_ki_annot`) | `api_ana_resolve_contract_label`, `api_ana_logic_deps_pred`, `api_ana_loop_annot_target` | `refute_buggy_ksa_ana_06_logic_deps_tapp_valid` / `fixed_ksa_ana_06_logic_deps_tapp_valid_satisfies_spec` |
<!-- END GENERATED: hooks-3 -->

### 3.3 AST Pretty-Printer (`./patches/printing.patch`, `#400`, `#402`, `#404`, `#406`, `#408`, `#409`)

<!-- BEGIN GENERATED: hooks-4 (python tools/ledger/render_docs.py) -->
| Issue | Defect ID | Upstream file & hook | Extracted `Kernel_stdlib_aux_core_rocq` symbol(s) | Rocq theorem pair ([`NegativeWitnesses.v`](../../kernel-stdlib-aux-verified/rocq/NegativeWitnesses.v)) |
| :--- | :--- | :--- | :--- | :--- |
| `#400` | `KSA_PRINT_01` | `cil_printer.ml` (`block_has_dangling_else` for nested `If`/`Loop`/ghost-else) | `api_print_c_stmt` | `refute_buggy_ksa_print_01_dangling_else_loop` / `fixed_ksa_print_01_dangling_else_loop_satisfies_spec` |
| `#402` | `KSA_PRINT_02` | `cil_printer.ml` (`ksa_should_print_coerce`, `Precedence.getParenthLevelLogic`, `TCast(true, ...)`) | `api_print_lterm` | `refute_buggy_ksa_print_02_tcast_coercion_prec` / `fixed_ksa_print_02_tcast_coercion_prec_satisfies_spec` |
| `#404` | `KSA_PRINT_03` | `cil_printer.ml` (`stmtkind` `If`-`Goto` elision guard when annotated/labeled) | `api_elide_if_goto` | `refute_buggy_ksa_print_03_if_goto_contract` / `fixed_ksa_print_03_if_goto_contract_satisfies_spec` |
| `#406` | `KSA_PRINT_04` | `cil_printer.ml` (`__asm__` template/operand/clobber C string escaping) | `api_encode_c_string` | `refute_buggy_ksa_print_04_asm_c_escape` / `fixed_ksa_print_04_asm_c_escape_satisfies_spec` |
| `#408` | `KSA_PRINT_05` | `cil_printer.ml` (`UnspecifiedSequence` ghost-safe delimiter emission) | `api_unspec_seq_open` | `refute_buggy_ksa_print_05_ghost_unspec_comment` / `fixed_ksa_print_05_ghost_unspec_comment_satisfies_spec` |
| `#409` | `KSA_PRINT_06` | `cil_printer.ml` (`name`, `term_lexpr_inner`, `pand_list`, `attrparam` `ACons`) | `api_print_acsl_label`, `api_needs_lexpr_inner_parens`, `api_fold_pand_chain`, `api_print_attrparam` | `refute_buggy_ksa_print_06_acsl_parens_labels_attrs` / `fixed_ksa_print_06_acsl_parens_labels_attrs_satisfies_spec` |
<!-- END GENERATED: hooks-4 -->

## 4. `share/libc/` Specification & C Stub Edits -> Rocq Theorem Mapping (`./patches/libc.patch`)

ACSL header contracts and C stubs in `share/libc/` are not extracted from OCaml; each of the 20 libc defect groups across the 35 patched `share/libc/` files is audited 1-to-1 against its formally proved refutation and soundness theorem pair in [`../../kernel-stdlib-aux-verified/rocq/NegativeWitnesses.v`](../../kernel-stdlib-aux-verified/rocq/NegativeWitnesses.v) and validated live under Eva, WP, and E-ACSL:

<!-- BEGIN GENERATED: hooks-5 (python tools/ledger/render_docs.py) -->
| Issue | Defect ID | Patched `share/libc/` file(s) | Summary of verified contract / stub fix | Rocq theorem pair ([`NegativeWitnesses.v`](../../kernel-stdlib-aux-verified/rocq/NegativeWitnesses.v)) |
| :--- | :--- | :--- | :--- | :--- |
| `#378` | `KSA_MATH_01` | `math.h`, `math.c` | `frexp`/`frexpf`/`frexpl`: sign-preserving `\abs(\result)` range `[0.5, 1.0)` with explicit `same_sign_pos`/`same_sign_neg` clauses | `refute_buggy_ksa_math_01_frexp_abs` / `fixed_ksa_math_01_frexp_abs_satisfies_spec` |
| `#379` | `KSA_MATH_02` | `math.h` | `fmod`/`fmodf`/`fmodl`: disjoint `assumes` behaviors without overlapping `x == 0` / `y == 0` / `NaN` contradictions | `refute_buggy_ksa_math_02_fmod_behaviors` / `fixed_ksa_math_02_fmod_behaviors_satisfies_spec` |
| `#380` | `KSA_MATH_03` | `math.h` | `sqrt`/`sqrtf`/`sqrtl`: IEEE-754 rounded `\round_double`/`\round_float` postcondition instead of unsound exact real equality | `refute_buggy_ksa_math_03_sqrt_exact_eq` / `fixed_ksa_math_03_sqrt_exact_eq_satisfies_spec` |
| `#381` | `KSA_MATH_04` | `math.h` | `atan2*`, `expf`, `powf`: sound `errno` assigns and underflow/domain behavior bounds | `refute_buggy_ksa_math_04_atan2_expf_powf` / `fixed_ksa_math_04_atan2_expf_powf_satisfies_spec` |
| `#382` | `KSA_MATH_05` | `math.h`, `float.h`, `__fc_gcc_builtins.h` | `is_finite_double` / `FLT_MAX` / `DBL_MAX` / GCC builtin finite bounds alignment | `refute_buggy_ksa_math_05_finite_double_float_h` / `fixed_ksa_math_05_finite_double_float_h_satisfies_spec` |
| `#383` | `KSA_FENV_01` | `fenv.h`, `fenv.c` | `FE_DFL_ENV` defined as `&__fc_fe_dfl_env` (valid read-only object) and sound `fe*` exception/environment assigns | `refute_buggy_ksa_fenv_01_fenv_dfl_except` / `fixed_ksa_fenv_01_fenv_dfl_except_satisfies_spec` |
| `#384` | `KSA_ATOMIC_01` | `stdatomic.h`, `stdatomic.c` | Signed `atomic_load` range, `atomic_store` single-evaluation macro hygiene, and `compare_exchange` single-memcpy fix | `refute_buggy_ksa_atomic_01_stdatomic_builtins` / `fixed_ksa_atomic_01_stdatomic_builtins_satisfies_spec` |
| `#385` | `KSA_POSIX_01` | `time.h`, `sys/time.h` | `strftime` `maxsize == 0` guard, `clock_gettime` error path, `setitimer`/`getitimer` `NULL` pointer behaviors | `refute_buggy_ksa_posix_01_time_itimer` / `fixed_ksa_posix_01_time_itimer_satisfies_spec` |
| `#386` | `KSA_POSIX_02` | `sys/socket.h`, `netdb.h`, `netdb.c` | `accept`/`recvfrom` truncated `*addrlen` and initialization soundness; `getaddrinfo` C stub allocation/length bounds | `refute_buggy_ksa_posix_02_socket_netdb` / `fixed_ksa_posix_02_socket_netdb_satisfies_spec` |
| `#387` | `KSA_POSIX_03` | `unistd.h`, `unistd.c`, `getopt.h` | `dup2` `oldfd == newfd` behavior; `getopt_long`/`getopt_long_only` `\valid_read` on `const struct option *` and `assigns *longind` | `refute_buggy_ksa_posix_03_unistd_getopt` / `fixed_ksa_posix_03_unistd_getopt_satisfies_spec` |
| `#388` | `KSA_POSIX_04` | `pthread.h`, `signal.h` | `pthread_cond_wait`/`pthread_mutex_lock` error returns and state assigns; `pthread_once` inline callback invocation without unsound `assigns`; `pthread_sigmask` result `0` or `EINVAL`, the one error POSIX lists | `refute_buggy_ksa_posix_04_pthread_signal` / `fixed_ksa_posix_04_pthread_signal_satisfies_spec` |
| `#389` | `KSA_POSIX_05` | `sys/msg.h`, `sys/resource.h`, `sys/sendfile.h`, `sys/stat.h`, `sys/wait.h`, `__fc_select.h` | `msgrcv`/`setrlimit`/`sendfile`/`stat`/`wait`/`waitpid`/`select` `NULL`-pointer, error-path, and buffer-size soundness | `refute_buggy_ksa_posix_05_msg_stat_wait_select` / `fixed_ksa_posix_05_msg_stat_wait_select_satisfies_spec` |
| `#396` | `KSA_LIBC_CORE_01` | `__fc_string_axiomatic.h`, `string.h` | `memset`/`memchr` `(unsigned char)` byte conversion in axioms and postconditions | `refute_buggy_ksa_libc_core_01_memset_memchr` / `fixed_ksa_libc_core_01_memset_memchr_satisfies_spec` |
| `#397` | `KSA_LIBC_CORE_02` | `stdio.h` | `ftell` `errno`/`-1L`, `ungetc` `(unsigned char)c`, `fgetpos` `\result == 0 ==> \initialized(pos)`, `ctermid`/`cuserid` `NULL`/user buffer behaviors | `refute_buggy_ksa_libc_core_02_stdio_ftell_ungetc` / `fixed_ksa_libc_core_02_stdio_ftell_ungetc_satisfies_spec` |
| `#398` | `KSA_LIBC_CORE_03` | `__fc_string_axiomatic.h`, `string.h` | `strnlen`, `strncpy`, `stpncpy`, `strncat` non-NUL-terminated `valid_read_nstring` soundness | `refute_buggy_ksa_libc_core_03_strnlen_nstring` / `fixed_ksa_libc_core_03_strnlen_nstring_satisfies_spec` |
| `#399` | `KSA_LIBC_CORE_04` | `stdlib.h`, `inttypes.h`, `wchar.h` | `strto*`/`wcsto*` `errno` preservation and `cannot_convert_nonnull_endptr` behavior | `refute_buggy_ksa_libc_core_04_strto_errno_endptr` / `fixed_ksa_libc_core_04_strto_errno_endptr_satisfies_spec` |
| `#401` | `KSA_LIBC_CORE_05` | `stdlib.h`, `string.h` | `strsep` `*stringp` assigns/postconditions; `strerror`/`strsignal` static buffer assigns; `strerror_r` `errno` assigns | `refute_buggy_ksa_libc_core_05_stdlib_string_assigns` / `fixed_ksa_libc_core_05_stdlib_string_assigns_satisfies_spec` |
| `#403` | `KSA_LIBC_CORE_06` | `wchar.h`, `argz.h` | `wchar.h` and `argz.h` missing destination/state `assigns` and validity guards | `refute_buggy_ksa_libc_core_06_wchar_argz_assigns` / `fixed_ksa_libc_core_06_wchar_argz_assigns_satisfies_spec` |
| `#405` | `KSA_LIBC_CORE_07` | `ctype.c`, `stdio.c`, `string.c`, `wchar.c` | `isblank` (`'\n'` false), `strcasecmp` unsigned byte ordering, `__fc_v_scanf`/`__fc_v_wscanf` C stubs | `refute_buggy_ksa_libc_core_07_libc_c_stubs` / `fixed_ksa_libc_core_07_libc_c_stubs_satisfies_spec` |
| `#407` | `KSA_LIBC_CORE_08` | `inttypes.h`, `stdio.h` | `imaxdiv` `INTMAX_MIN / -1` overflow guard; `renameat`/`renameat2` `newdirfd` check; `perror` `*__fc_stderr` + `NULL` tolerance | `refute_buggy_ksa_libc_core_08_imaxdiv_renameat_perror` / `fixed_ksa_libc_core_08_imaxdiv_renameat_perror_satisfies_spec` |
<!-- END GENERATED: hooks-5 -->

## 5. Candid TCB Boundaries

Everything outside the extracted `Kernel_stdlib_aux_core_rocq` module remains in the unverified TCB and is explicitly audited below:

1. **OCaml marshaling adapters:** Thin projections converting Frama-C CIL/ACSL AST nodes (`typ`, `exp`, `stmt`, `term`, `predicate`, `attrparam`, format ASTs, CFG/callgraph vertices) to and from the pure Rocq algebraic types (`Z.t`, `scanf_spec`, `c_stmt`, `lterm`, `catch_frame`, `bit_field_desc`).
2. **Dune library wiring:** [`./verified_v6_cores.dune`](./verified_v6_cores.dune) and [`./patches/lib_reexport.patch`](./patches/lib_reexport.patch) (`+1/-1` on `src/lib/dune`), plus an order-independent fallback in [`./apply_v6_patch.sh`](./apply_v6_patch.sh) so `v6_patch` composes cleanly regardless of whether sibling layers (such as `hptmap_kernel_patch`) patch `src/lib/dune` first.
3. **`share/libc/` headers and C stubs (`./patches/libc.patch`):** Hand-edited ACSL contracts and C stub implementations under `share/libc/` (35 files), audited 1-to-1 against `NegativeWitnesses.v` and cross-checked live under Eva, WP (`qed,alt-ergo`), and E-ACSL via [`./reproducers/check_libc_sanity.py`](./reproducers/check_libc_sanity.py) to confirm zero annotation parse errors and zero `\false` contract contradictions.
4. **Targeted kernel adapter boundaries:**
   - `variadic/standard.ml` (`#412`): `printf_s_precond` and `scanf_ensures_init_b` in the extracted Rocq core are concrete boolean evaluators over runtime buffers/return values, whereas `standard.ml` generates symbolic ACSL `requires`/`ensures` formulas at variadic-translation time. Rather than disguising this with dummy constant probes, `format_parser.ml` routes literal precision parsing genuinely through `Ksa.api_var_parse_precision_literal`, and `standard.ml` directly emits the exact symbolic ACSL formulas matching `fixed_ksa_var_03_neg_prec_scanf_init_satisfies_spec` (including C99 7.19.6.2p12 `%n` exclusion from the returned `scanf` conversion count, regression-tested in [`./reproducers/check_v6_ksa.py`](./reproducers/check_v6_ksa.py)).
   - `logic_deps.ml` (`#395`): passes real mapped labels and terms of all `Tapp (li, lbls, args)` nodes to `Ksa.api_ana_logic_deps_pred`; when Rocq returns `DepZone` (unlabeled pure applications), the visitor descends normally (`Cil.DoChildren`), and when Rocq returns `DepTop` (labeled memory-reading applications), the adapter expands `LBterm`/`LBreads` definitions with formal-label substitution and a cycle guard (`visiting_li`) so Slicing completes without aborting on unimplemented logic applications.
   - `pthread.h` (`#388`): `pthread_once` is provided as a `static inline` C body invoking `init_routine()` directly rather than declaring an unsound finite `assigns` clause for an arbitrary callback.
   - `cil_printer.ml` (`#400`--`#409`): every patched pretty-printing witness is validated for both Frama-C reparse and `gcc -std=c99 -Wall -Werror` clean compilation (`6/6` round-trips).
5. **Toolchain and external provers:** OCaml `5.5.2`, Zarith `1.14`, shared `zarith_shim.ml` (121 LoC), Dune, `gcc`, Alt-Ergo, Why3, and all unpatched Frama-C kernel/plugin code remain in the TCB.
