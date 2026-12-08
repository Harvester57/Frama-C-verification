# Trusted Computing Base Audit: `Cil_core`

Scope: [`./rocq/`](./rocq/) (Rocq development, extraction) and [`./diff/`](./diff/) (differential campaign) of Stage 34, checked against Frama-C `35.0~~dev (Bromine)` (git `438c6df4c2`). Numbers below are those of [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

## 1. Proof Checker and Libraries

- Rocq 9.2.0 (`rocq-core`, `coq-core`, `rocq-stdlib` 9.2.0), Flocq 4.2.2, CompCert 3.18 (`coq-compcert`), OCaml 5.5.2, Zarith 1.14, installed by [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq), whose `RUN` layers before `LABEL` are identical to the other Track B stages.
- The bridge imports CompCert directly (`compcert.lib.{Integers,Floats,Coqlib,Maps}`, `compcert.common.{Errors,Values,AST,Events,Globalenvs,Memory}`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`); there is no mirrored CompCert definition and no `Transparent` override.

## 2. Axiom Audit

- Gate 1 rejects `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context` and `Abort` in comment-stripped sources; 0 found.
- Gate 3 prints the assumptions of all 121 Theorems ([`./rocq/Extract.v`](./rocq/Extract.v)) and accepts three classes only: 86 closed under the global context; 32 depending on the four Stdlib.Reals axioms (`ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `FunctionalExtensionality.functional_extensionality_dep`, `Classical_Prop.classic`), reached through Flocq's real-number specifications of `Floats` and CompCert's `Integers`/`Cop` definitions; 3 depending on these plus CompCert's `Events.external_functions_sem` and `Events.inline_assembly_sem`, all `ClightBigstep` examples of the bridge. Unexpected axioms: none.
- Per-file ceilings: `CilTypes`, `CilConstFold`, `CilLayout` and `CilInit` are closed; `CilFloatFold`, `CilApi` (whose three Theorems are closed) and `NegativeWitnesses` (its float witnesses) may use the Reals axioms; only `CilCompCertBridge` may use the `Events` parameters. The 109 Lemmas are not printed; every Theorem depending on them is.

## 3. Scope and Modeling Caveats

- Undefined behavior is explicit: the strict evaluator of [`./rocq/CilConstFold.v`](./rocq/CilConstFold.v) returns `None` on signed overflow, division or remainder by zero, `MIN / -1`, out-of-range shift counts and left shifts of negative or overflowing signed values (C99 6.5p5, 6.5.5p5-6, 6.5.7p3-4). `const_fold_sound` states that the verified folder preserves this value in every environment, so a folded constant is the C99 value and an expression with undefined behavior is not folded away.
- CompCert's `Cop` models the target, not ISO C: it wraps signed `+`, `-`, `*` and `<<`. The bridge therefore proves agreement with `Cop` where C99 defines the result across all 16 non-lazy binary operations (`+`, `-`, `*`, `/`, `%`, `<<`, `>>`, `&`, `|`, `^`, `==`, `!=`, `<`, `>`, `<=`, `>=`) and all 32-bit and 64-bit promoted integer kinds (`bridge_fold_binop`, `bridge_const_fold_cop`), proves exact definedness equivalence for `/`, `%`, and `>>`, proves `bridge_need_cast` over all 12x12 integer kind pairs against `Cop.sem_cast`, and shows that on overflow `Cop` agrees with the truncating upstream folder (`bridge_overflow_gap`); the strict evaluator is the reference for soundness.
- CompCert's `Ctypes` has no `packed` attribute semantics for bit-fields and no bit-fields wider than `int`; `bridge_bitsizeof_struct` covers structs of plain members and `int`-sized bit-fields only. `packed`, zero-width and `long long` bit-fields are covered by the gcc and clang facts measured by the C99 oracle (`gcc_layout_facts`, `x86_32_layout_facts`, including gcc's `-m32` rule for `long long` bit-fields, whose storage unit is aligned to 4 bytes) and by Parts A, C and D.
- The layout model covers the System V gcc rules of the `gcc_x86_64` and `gcc_x86_32` machdeps. MSVC layouts, `__attribute__((aligned))` on bit-fields and flexible array members are not modeled.
- Frama-C 35 replaced `alignOf_int` by `Cil.bytesAlignOf`; Part D probes the latter.
- The upstream models (`*_upstream`) are faithful to the observed upstream behavior; Part D checks them against live `Cil` functions on 12,754 cases on both machdeps (all agree). Upstream `need_cast` elides a cast only between equal types; the verified `need_cast` also elides value-preserving widenings (`cast_elision_sound`), which accounts for 48 of the Part D differences per machdep.
- Scope of the folding defects: #199, #200, #203 and #204 need `-constfold`; #210 needs `-keep-logical-operators -constfold`; #201, #202 and #205 to #209 occur in every mode. The `_Bool` cast truncation of `Cil.constFold` (#211) and its unnormalized `&&` / `||` in default mode are reachable through the OCaml API only (the C front end normalizes them); #211 has no `WITNESS` entry because gate 6 requires a live C reproducer.
- Not modeled: floating-point arithmetic folding beyond conversions and literals, `long double`, complex types, pointer arithmetic in constant expressions, string-literal initializers, compound literals, GNU extensions other than `packed` and `aligned`.

## 4. Extraction and OCaml Runtime

- Extraction uses the Zarith mapping of the other stages ([`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), [`./rocq/float_shim.ml`](./rocq/float_shim.ml), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c)), byte-identical to `fval-verified/rocq` (gate 1). The `Extract Inductive` / `Extract Inlined Constant` directives are trusted.
- One `Extract Constant` replaces Flocq's `BSN2B'`, whose `NaN` case is excluded by a proof argument and would otherwise extract to `assert false`; the replacement is total and agrees with it on every reachable input.
- Gate 4 checks the fresh extraction against the committed files (byte-identical, LF, ASCII) and rejects `Obj.magic`, `assert false`, `==`, `ref`, `:=`, `mutable`, `Rdefinitions` and `Classical`; gate 5 compiles it with OCaml 5.5.2 and Zarith, checks the 47-value interface against [`./rocq/CilApi.v`](./rocq/CilApi.v) and runs the smoke tests.
- Floats are extracted as Flocq's inductive `binary_float`; conversions run on the extracted Flocq code, not on hardware floats.

## 5. Differential Campaign Trust Assumptions

- Both campaigns run offline (`--network=none`) in ephemeral containers created with `docker create`, fed with `docker cp`, and removed with `docker rm -f`; no bind mount.
- Ground truth: the C99 oracle (4-way byte-identical, gcc ASan+UBSan clean), gcc and clang at `-O0` and `-O2` agreeing on every Part B and Part C program, UBSan on every Part C program, exact Python big-integer evaluation for Part C, and the defined-behavior records of the defect shapes. gcc layouts for `-m32` were measured from the `.data` bytes of static initializers. clang sanitizers are unavailable in `framac-dropin-src:local`; gcc's are used.
- Live observations: values are read from `Frama_C_show_each_*` output of `frama-c -eva` (with and without `-constfold`), alarms from the Eva summary, rejections from `User Error` messages. Part D calls the kernel functions directly from a module loaded with `-load-module`, with `-keep-unused-types` so that the Part C struct types stay in the AST.
- Part C excludes the shapes of ten defects (undefined behavior, floats, `const` and `volatile` globals, brace lists after a designator of the same subobject, union initializers, VLAs); a live mismatch is accepted only when gcc, clang, UBSan, the Python truth and the model agree and the mismatch matches a confirmed defect (`attribute_seeded_mismatch` in [`./diff/diff_driver.py`](./diff/diff_driver.py)). Defects #208 and #209 were found by Part C; their shapes are attributed rather than excluded.
