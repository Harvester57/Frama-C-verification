# Swarm Execution & Verification Plan: Formally Verified `Cvalue_core` (`cvalue-verified/`)

> **Status: COMPLETED**
>
> **Milestone summary (`cvalue-verified/`):**
> - **M1 (Unified `Ival` + Bit Reinterpretation + C99 Oracle):** `CvalTypes.v` (`392` LoC), `IntSet.v` (`856` LoC, `35` Theorems), `IvalUnified.v` (`3,314` LoC, `93` Theorems), and 4-way bit-exact `c99_cvalue_oracle.c` (`18,231` records, `54,618` checks, `0` failures).
> - **M2 (`Addresses.Bytes` + `Cvalue.V` Core):** `CvalSpec.v` (`1,602` LoC, `54` Theorems), `CvalLattice.v` (`1,647` LoC, `22` Theorems), and `CvalPointerArith.v` (`1,307` LoC, `42` Theorems).
> - **M3 (`Cvalue_forward`/`Cvalue_backward` + Upstream CompCert `3.18` `Values` Bridge + Live Frama-C Diff):** `CvalForwardBackward.v` (`3,619` LoC, `61` Theorems), `CvalApi.v` (`106` exported ops), `CvalCompCertBridge.v` (`1,720` LoC, `60` Theorems, `0` manual mirrors), `NegativeWitnesses.v`, `Extract.v`, and live Frama-C `34.0~beta` differential harness (`5,991` cases, `0` `Cvalue_core` failures, `8` targeted bugs + `Ival.widen` float crash reproduced and fixed).
> - **M4 (End-to-End Composition with `Offsetmap_core` + Full QA):** `CvalOffsetmapBridge.v` (`826` LoC, `54` Theorems, 100% discrete), `verify.sh`, `test_cvalue_verified.py`, [`../cvalue-verified/README.md`](../cvalue-verified/README.md), and [`../cvalue-verified/TCB_AUDIT.md`](../cvalue-verified/TCB_AUDIT.md).
>
> **Completed prerequisites:**
> - [`Ival_core`](../ival-verified/README.md) — 32 ops, `294` statements (`127/127` `Closed under the global context`), `59` upstream CompCert `3.18` `Integers` bridge theorems, 3 bugs refuted.
> - [`Fval_core`](../fval-verified/README.md) — 45 ops, `433` statements (`92` closed + `70` Flocq `Stdlib.Reals`-only, `0` custom axioms), `48` upstream CompCert `3.18` `Floats` bridge theorems, 3 bugs refuted.
> - [`Offsetmap_core`](../offsetmap-verified/README.md) — 66 ops, `471` statements (`174/181` closed + `7` `Stdlib.Reals`-only, `0` custom axioms), `26` upstream CompCert `3.18` `Memdata`/`Memory` bridge theorems, 4 bugs refuted.
>
> This document is the authoritative engineering and `/swarm` orchestration blueprint for **`Cvalue_core` (`cvalue-verified/`)**: climbing directly above `Ival_core` and `Fval_core` to formally verify Frama-C `34.0~beta`'s unified integer/float/pointer abstract value domain (`Int_set`, `Ival`, `Addresses.Bytes`, `Cvalue.V`, `Cvalue_forward`, and `Cvalue_backward`) and compose it end-to-end with `Offsetmap_core`.

---

## 1. Unified Stack & Mandatory Repository Rules

All rules in [`../AGENTS.md`](../AGENTS.md) apply strictly across every worker in the swarm:

1. **Standardized Track B Toolchain (Zero Stack Drift):**
   - Image `cvalue-rocq:local` from `cvalue-verified/docker/Dockerfile.rocq` MUST have **byte-identical `ARG`/`FROM`/`RUN`/`ENV` layers before `LABEL`** matching [`../offsetmap-verified/docker/Dockerfile.rocq`](../offsetmap-verified/docker/Dockerfile.rocq) and [`../fval-verified/docker/Dockerfile.rocq`](../fval-verified/docker/Dockerfile.rocq) so Docker layer-cache builds are instant:
     - `ocaml/opam:debian-13-ocaml-5.5@sha256:2f2870cc00eb7f66d39715193466107a3f1abd71fed09f078505b02bb21488dd`
     - `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `zarith.1.14`, `dune`, `ocamlfind`.
2. **Direct Upstream CompCert `3.18` Imports (Zero Manual Mirrors):**
   - Import `compcert.common.Values`, `compcert.lib.Integers`, `compcert.lib.Floats`, `compcert.lib.IEEE754_extra`, `compcert.common.Memdata`, and `compcert.common.Memory` directly from `coq-compcert.3.18`.
   - Do **not** create any manual CompCert mirror file (no `CompCertValuesSpec.v`).
3. **Offline Docker Execution on Windows OneDrive (Docker VMM):**
   - Never use `-v` host bind mounts for heavy I/O (`dune build`, `ocamlopt`, `verify.sh`, `run_diff.sh`).
   - Always execute offline (`--network=none`) containers via `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f`, copying inputs into a writable container directory (`cp -r /tmp/src /tmp/work`) when running inside non-root `opam` images.
4. **Proof, Extraction & Repo Hygiene Gates:**
   - Zero `Admitted`, zero `Axiom`/`Parameter`/`Conjecture`/`Variable`, zero custom axioms.
   - `Print Assumptions` audited on 100% of top-level theorems inside `cvalue-verified/rocq/verify.sh`:
     - All discrete theorems (set/integer/pointer/lattice/alarm/discrete CompCert `Values`) MUST print `Closed under the global context`.
     - Only Flocq/CompCert real-valued floating-point & bit-reinterpretation theorems may depend on the 4 standard `Stdlib.Reals` axioms (`sig_not_dec`, `sig_forall_dec`, `classic`, `functional_extensionality_dep`).
   - Extracted `cvalue_core_rocq.ml`/`.mli`: zero `Obj.magic`, zero `assert false`, zero physical equality `==`, zero mutable references (`ref`, `:=`).
   - Zero `.lia.cache`/`.nia.cache`/`.nra.cache` files in the repo; LF line endings everywhere; explicit `./` or `../` Markdown relative links; zero emojis anywhere.
5. **Upstream Frama-C Bug Reporting Policy:**
   - Do **not** create ad-hoc upstream bug reports inside `Frama-C-Verification`.
   - Any newly discovered upstream Frama-C `34.0~beta` defects MUST be formally refuted in `cvalue-verified/rocq/NegativeWitnesses.v`, reproduced live in `cvalue-verified/diff/diff_probe.ml`, and — if requested/scheduled — packaged in `c:/Users/Florian/OneDrive/Documents/Dev/frama-c/docs/upstream/frama-c/` following `/upstream-bug-report`. Never file, comment, edit, or push to GitLab without explicit owner go-ahead.

---

## 2. Architectural Scope & Target `CVALUE_CORE` Signature

Grounded in Frama-C `34.0~beta`'s `int_set.mli`, `int_val.mli`, `ival.mli`, `addresses.mli`, `cvalue.mli`, `cvalue_forward.mli`, and `cvalue_backward.mli`, `Cvalue_core` is organized into four cleanly layered tiers:

### Tier 1: `Int_set` & Unified `Ival` (`IntSet.v`, `IvalUnified.v`)
- **Types:**
  - `int_set := list Z` (canonical strictly ascending list, `0 <= length <= small_cardinal`, default `small_cardinal = 8` matching Frama-C's default `Ival.get_small_cardinal ()`, parameterized in Rocq with `0 <= small_cardinal` so proofs hold for any configured bound).
  - `ival := ISet (s : int_set) | IFloat (p : fprec) (fv : fval) | ITop (iv : IvalSpec.ival)` (where `ISet []` is canonical `Bottom`, `IFloat` wraps verified `FvalSpec.fval` with `Single | Double`, and `ITop` wraps verified non-empty `IvalSpec.ival`).
- **Concrete Semantics:**
  - Concrete scalar value `cscalar := CSInt (z : Z) | CSFloat (p : fprec) (f : bsn_float p)` with `gamma_ival : ival -> cscalar -> Prop` (note: matching Frama-C's `Ival.is_zero` / `contains_zero`, `ISet [0]` represents integer `0` and also coerces cleanly to `+0.0` when projected as float via `project_float`).
- **Operations (~26):**
  - Constructors & promotion/demotion: `iv_bottom`, `iv_zero`, `iv_one`, `iv_top`, `iv_inject_singleton`, `iv_inject_set`, `iv_inject_range`, `iv_inject_interval`, `iv_inject_float`, `iv_is_bottom`, `iv_is_zero`, `iv_is_int`, `iv_is_float`, `iv_contains_zero`, `iv_contains_non_zero`, `iv_cardinal_zero_or_one`, `iv_project_small_set`.
  - Lattice: `iv_is_included`, `iv_join`, `iv_narrow`, `iv_widen`.
  - Integer & float transfer delegation: `iv_add_int`, `iv_sub_int`, `iv_mul`, `iv_div`, `iv_c_rem`, `iv_cast_int_to_int`, `iv_bitwise_and/or/xor/not`, `iv_shift_left`, `iv_shift_right`, `iv_forward_comp_int` (fixing Frama-C's `int_val.ml:549` `intersects i2 i2` defect!), `iv_backward_comp_int_left`, `iv_backward_mult_int_left`.
  - **IEEE-754 bit-level reinterpretation & inverse casts (critical new proofs):**
    - `iv_reinterpret_as_float (p : fprec) (iv : ival) : ival` (Flocq `IEEE754.Bits.binary_float_of_bits` / `bits_of_b32` / `bits_of_b64`, handling sign-magnitude vs. two's-complement monotonicity flip on negative floats, `-0.0` = `0x80000000` / `0x8000000000000000`, subnormals, and NaN payload bit ranges).
    - `iv_reinterpret_as_int (signed : bool) (size : Z) (iv : ival) : ival`.
    - `iv_cast_float_to_int (signed : bool) (size : Z) (iv : ival) : ival`.
    - `iv_cast_int_to_float (p : fprec) (iv : ival) : ival`.
    - `iv_cast_float_to_int_inverse (p : fprec) (iv : ival) : option ival` (truncation toward zero: `(-1.0, +1.0)` including `-0.0` maps to `0`).
    - `iv_cast_int_to_float_inverse (p : fprec) (iv : ival) : option ival` (exact rounding-boundary pre-image near `+-2^24`, `+-2^53`).

### Tier 2: `Addresses.Bytes` & `Cvalue.V` (`CvalSpec.v`, `CvalLattice.v`, `CvalPointerArith.v`)
- **Types:**
  - `base_id := Z` with `base_null := 0` (`Base.Null` for scalars/integers/floats) and positive `b > 0` for concrete object bases, plus a validity map `base_env := base_id -> base_validity` (reusing `base_validity` semantics from `Offsetmap_core`).
  - `base_set := BSTop | BSFin (bs : list base_id)` (canonical sorted deduplicated list).
  - `origin := Z` (opaque origin tag for garbled mix).
  - `cval := CVTop (bs : base_set) (org : origin) | CVMap (m : list (base_id * ival))` (canonical strictly ascending by `base_id`, every bound `ival` strictly non-bottom; `CVMap []` is canonical `Bottom`).
- **Concrete Semantics:**
  - `cval_conc := CCInt (z : Z) | CCFloat (p : fprec) (f : bsn_float p) | CCPtr (b : base_id) (ofs : Z) | CCGarbled (bs : base_set)` (with `b > 0` for `CCPtr`, `Base.Null` binding `CCInt`/`CCFloat`).
- **Operations (~30):**
  - Constructors & predicates: `cv_bottom`, `cv_top`, `cv_top_int`, `cv_singleton_zero`, `cv_inject_int`, `cv_inject_ival`, `cv_inject_float`, `cv_inject_ptr`, `cv_is_bottom`, `cv_is_arithmetic`, `cv_is_isotropic`, `cv_contains_zero`, `cv_contains_non_zero`, `cv_cardinal_zero_or_one`, `cv_may_reach`.
  - Lattice & base transforms: `cv_is_included`, `cv_join`, `cv_narrow`, `cv_widen`, `cv_topify_with_origin`, `cv_filter_base`, `cv_remove_escaping_locals`, `cv_replace_base`.
  - Pointer & scalar arithmetic: `cv_add_untyped (factor : Z)`, `cv_sub_untyped_pointwise (factor : Z)`, `cv_cast_int_to_int (size : Z) (signed : bool)` (wraps `Base.Null` scalars while **preserving non-null pointer offsets** per `cvalue.mli`!), `cv_mul`, `cv_div`, `cv_c_rem`, `cv_shift_left`, `cv_shift_right`, `cv_bitwise_and/or/xor/not`, `cv_forward_comp_int`, `cv_backward_comp_int_left`, `cv_backward_comp_float_left_true/false`, `cv_backward_mult_int_left`.
  - `Offsetmap_lattice_with_isotropy.S` bit-slice operations: `cv_anisotropic_cast`, `cv_extract_bits`, `cv_shift_bits`, `cv_merge_distinct_bits`, `cv_merge_neutral_element`.

### Tier 3: `Cvalue_forward` & `Cvalue_backward` (`CvalForwardBackward.v`)
- **Alarm Truth Type:** `atruth A := TTrue | TFalse | TUnknown (reduced : A)` matching Frama-C's `[ `True | `False | `Unknown of 'a ]`.
- **Alarm Soundness Contract:**
  - `TTrue` implies every concrete value in `gamma v` satisfies the C99 no-UB predicate `P`.
  - `TFalse` implies no concrete value in `gamma v` satisfies `P`.
  - `TUnknown r` implies `wf r` and every concrete value in `gamma v` satisfying `P` belongs to `gamma r`.
- **Operations (~16):**
  - Alarm guards: `assume_non_zero`, `assume_bounded`, `assume_not_nan`, `assume_pointer`, `assume_aligned`, `assume_comparable` (handling same-base, distinct-base, `NULL`, one-past-the-end, and weak-validity pointers).
  - Forward evaluation: `forward_unop`, `forward_binop_int`, `forward_binop_float`, `forward_cast`, `rewrap_integer`, `reinterpret`.
  - Backward evaluation: `backward_unop`, `backward_binop` (including **sound overflow-guarded `Mult`** and **sound `Shiftlt`** matching Frama-C's `cvalue_backward.ml` semantics while strictly more precise where Frama-C returns `None`!), `backward_cast`.

### Tier 4: Direct Upstream CompCert `3.18` `Values` Bridge & `Offsetmap_core` Composition (`CvalCompCertBridge.v`, `CvalOffsetmapBridge.v`)
- **Direct Upstream CompCert `3.18` Bridge (`CvalCompCertBridge.v`):**
  - Imports `compcert.common.Values`, `compcert.lib.Integers`, `compcert.lib.Floats`, `compcert.lib.IEEE754_extra`, `compcert.common.Memory` directly.
  - Defines `gamma_cc_val (env : block_map) (cv : cval) (v : Values.val) : Prop` relating `Vint`, `Vlong`, `Vfloat`, `Vsingle`, `Vptr b ofs` (with `Vundef` explicitly guarded under C99 no-UB preconditions).
  - Proves end-to-end soundness for: `Val.add` / `Val.addl` (int+int and ptr+int), `Val.sub` / `Val.subl` (int-int, ptr-int, same-block ptr-ptr), `Val.mul` / `Val.divs` / `Val.divu` / `Val.mods` / `Val.modu`, `Val.shl` / `Val.shr` / `Val.shru`, `Val.and` / `Val.or` / `Val.xor`, `Val.cmp` / `Val.cmpu` (including pointer comparisons against `Mem.valid_pointer` / `Mem.weak_valid_pointer`), `Val.addf` / `Val.subf` / `Val.mulf` / `Val.divf` / `Val.cmpf`, `Val.bits_of_single` / `Val.single_of_bits` / `Val.bits_of_float` / `Val.float_of_bits`, `Val.singleoffloat` / `Val.floatofsingle`, `Val.intoffloat` / `Val.intuoffloat` / `Val.floatofint` / `Val.floatofintu`, and alarm-guard soundness (`assume_non_zero`, `assume_bounded`, `assume_not_nan`, `assume_comparable`).
- **End-to-End Composition with `Offsetmap_core` (`CvalOffsetmapBridge.v`):**
  - Proves that verified `Cvalue_core` (`cval` wrapped with `{ v_init; v_esc }`) satisfies all `OFFSETMAP_VALUE` / `Offsetmap_lattice_with_isotropy.S` soundness axioms required by [`Offsetmap_core`](../offsetmap-verified/README.md), plus a scalar embedding homomorphism between `Cvalue_core` and `Offsetmap_core.VOrUninit`, closing the verified stack from raw bits up through `Ival`/`Fval`/`Cvalue.V`/`Offsetmap`.

---

## 3. Rocq Theory Composition & Multi-Theory `dune` Build Strategy

To avoid duplicating the ~23,000 LoC of already-proved Rocq files in `ival-verified/`, `fval-verified/`, and `offsetmap-verified/`, `cvalue-verified/rocq/` imports them directly as sibling dune theories during isolated offline builds:

- **`cvalue-verified/rocq/dune`:**
  ```dune
  (rocq.theory
   (name CvalueVerified)
   (theories Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified))
  ```
- **How `cvalue-verified/rocq/verify.sh` builds cleanly without touching sibling directories:**
  - Locates `IVAL_ROCQ_DIR` (default `../../ival-verified/rocq`), `FVAL_ROCQ_DIR` (default `../../fval-verified/rocq`), and `OFFSETMAP_ROCQ_DIR` (default `../../offsetmap-verified/rocq`).
  - Stages a clean temporary `$WORK_DIR` with a root `dune-project` (`(lang dune 3.21)` `(using rocq 0.11)`) and four subdirectories:
    - `$WORK_DIR/ival/` (only the core `.v` files + `dune` from `ival-verified/rocq/`, excluding `Extract.v` so extraction does not re-emit `ival_core_rocq.ml`),
    - `$WORK_DIR/fval/` (core `.v` files + `dune` from `fval-verified/rocq/`, excluding `Extract.v`),
    - `$WORK_DIR/offsetmap/` (core `.v` files + `dune` from `offsetmap-verified/rocq/`, excluding `Extract.v`),
    - `$WORK_DIR/cvalue/` (all `cvalue-verified/rocq/*.v` + `dune`).
  - Runs `dune build --build-dir "$BUILD_DIR"` inside `$WORK_DIR`. Because `IvalVerified`, `FvalVerified`, and `OffsetmapVerified` are already zero-axiom clean on `rocq-core.9.2.0` + `coq-compcert.3.18`, dune compiles all four theories in parallel cleanly with zero cache pollution in the repo!
- **Audited Extraction Shims (`cvalue-verified/rocq/`):**
  - Reuse byte-identical audited `zarith_shim.ml` (`121` LoC), `float_shim.ml` (`361` LoC), and `float_shim_stubs.c` (`125` LoC) from [`../fval-verified/rocq/`](../fval-verified/rocq/) (with automated diff/parity check in `test_cvalue_verified.py` so shim drift is impossible).

---

## 4. Planned File Layout (`cvalue-verified/`)

| File | Responsibility | Target Proof / Validation Role |
| :--- | :--- | :--- |
| `docker/Dockerfile.rocq` | Track B image (`cvalue-rocq:local`) | Identical `RUN` layers before `LABEL` as `offsetmap-verified/docker/Dockerfile.rocq` |
| `rocq/dune`, `rocq/dune-project` | `CvalueVerified` theory config | Depends on `Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified` |
| `rocq/CvalTypes.v` | Shared core types & concrete semantics | `int_set`, `ival`, `base_id`, `base_set`, `origin`, `cval`, `atruth`, `cscalar`, `cval_conc`, `gamma_ival`, `gamma_cval` |
| `rocq/IntSet.v` | Canonical sorted finite integer sets | Promotion/demotion to `IvalSpec.ival`, exact pairwise lattice/arith/bitwise ops |
| `rocq/IvalUnified.v` | Unified `Ival` (`Set \| Float \| Top`) | Lattice, arithmetic, fixed `forward_comp_int`, Flocq `B2bits`/`bits2B` reinterpretation, inverse float/int casts |
| `rocq/CvalSpec.v` | `Addresses.Bytes` & `Cvalue.V` constructors | Sorted-map `wf_cval`, `gamma_cval`, constructors, predicates, base filters/replacements |
| `rocq/CvalLattice.v` | Lattice & `Offsetmap_lattice_with_isotropy.S` | `is_included`, `join`, `narrow`, `widen`, `topify_with_origin`, `is_isotropic`, `extract_bits`, `shift_bits`, `merge_distinct_bits` |
| `rocq/CvalPointerArith.v` | Pointer & scalar transfer functions | `add_untyped`, `sub_untyped_pointwise`, `cast_int_to_int` (scalar wrap vs. pointer preservation), bitwise/shifts, pointer/int/float comparisons & backward ops |
| `rocq/CvalForwardBackward.v` | `Cvalue_forward` & `Cvalue_backward` | `assume_*` alarm soundness, `forward_unop/binop/cast`, `backward_unop/binop/cast` (including sound `Mult` & `Shiftlt`) |
| `rocq/CvalApi.v` | Clean non-dependent extraction API | Unified `CVALUE_CORE` surface (~72 operations) with zero `Obj.magic` / `assert false` |
| `rocq/CvalCompCertBridge.v` | Direct upstream CompCert `3.18` `Values` bridge | End-to-end C99 soundness against `compcert.common.Values` (`Vint`, `Vlong`, `Vsingle`, `Vfloat`, `Vptr`) |
| `rocq/CvalOffsetmapBridge.v` | M4 composition with `Offsetmap_core` | Proves `Cvalue_core` satisfies `Offsetmap_core`'s `OFFSETMAP_VALUE` laws + scalar embedding |
| `rocq/NegativeWitnesses.v` | Formal refutations of live Frama-C `34.0~beta` bugs | `int_val.ml:549` (`intersects i2 i2`) + every newly discovered `Ival`/`Addresses`/`Cvalue` soundness/crash defect |
| `rocq/Extract.v` | `Print Assumptions` audit + OCaml extraction | Audits 100% of top-level theorems; extracts `extracted/cvalue_core_rocq.ml`/`.mli` |
| `rocq/zarith_shim.ml`, `float_shim.ml`, `float_shim_stubs.c` | Audited runtime shims | Byte-identical reuse from `fval-verified/rocq/` |
| `rocq/verify.sh`, `rocq/rocq_report.json` | Offline verification & reporting driver | Proof-hole check, isolated dune build, `Print Assumptions` audit, `ocamlopt` + signature check |
| `diff/c99_cvalue_oracle.c` | Real C99 `gcc`/`clang` ground-truth oracle | 4-way (`gcc -O2/-O0`, `clang -O2/-O0`) bit-exact `memcpy` float/int reinterpretation, pointer arith/sub/cmp, casts |
| `diff/diff_probe.ml`, `diff/run_diff.sh`, `diff/diff_report.json` | Live Frama-C `34.0~beta` differential harness | Sweeps `Ival`, `Addresses.Bytes`, `Cvalue.V`, `Cvalue_forward`, `Cvalue_backward` + C99 oracle check |
| `tests/test_cvalue_verified.py` | Host unit + offline Docker integration suite | Report validation, hygiene, shim parity, LF/link/emoji checks, `FRAMAC_DOCKER_TESTS=1` replay via `docker cp` |
| `README.md`, `TCB_AUDIT.md` | Domain documentation & full TCB audit | Exact metrics from JSON reports, axiom breakdown, symbol-by-symbol shim audit, precision & bug summary |

---

## 5. High-Value Bug-Hunting Targets in Frama-C `34.0~beta`

Direct the `diff-hunter` worker to aggressively fuzz these historically fragile surfaces in `int_set.ml`, `int_val.ml`, `ival.ml`, `addresses.ml`, `cvalue.ml`, `cvalue_forward.ml`, and `cvalue_backward.ml`:

1. **Known defect (`int_val.ml:549`):** `intersects i2 i2` typo instead of `intersects i1 i2` in `Int_val.forward_comp` (already surfaced by `Ival_core`; formally refute in `NegativeWitnesses.v`).
2. **IEEE-754 bit-level reinterpretation (`reinterpret_as_float` / `reinterpret_as_int` in `ival.ml` & `cvalue.ml`):**
   - Sign-magnitude vs. two's-complement ordering inversion across negative floats (`-0.0` = `0x80000000` / `0x8000000000000000`, `-inf` = `0xff800000` / `0xfff0000000000000`).
   - Intervals straddling `0`, `0x7fffffff`/`0x80000000`, subnormal boundaries, and signaling/quiet NaN bit ranges (`0x7f800001..0x7fffffff`, `0xff800001..0xffffffff`).
   - Reinterpreting mixed pointer + integer values (`Base.Null` + non-null base) as float.
3. **Inverse float/int casts (`cast_int_to_float_inverse`, `cast_float_to_int_inverse`):**
   - Off-by-one rounding boundaries near `+-2^24` (Single) and `+-2^53` (Double), `+-inf`, `NaN`, and truncation toward zero (`(-1.0, +1.0)` including `-0.0` -> `0`).
4. **Pointer arithmetic, `add_untyped ~factor`, `sub_untyped_pointwise`, and garbled mix (`addresses.ml`, `cvalue.ml`):**
   - Same-base vs. distinct-base vs. `Base.Null` subtraction (`(int)&t[1] - (int)&t[2]`), `factor = 0` or negative `factor`, `add_untyped_under` on overlapping/garbled operands.
   - `cast_int_to_int` when `v` mixes `Base.Null` and non-null bases, or wraps a small-width cast on a garbled mix.
   - `extract_bits` / `shift_bits` / `merge_distinct_bits` on mixed `Float`, `Set`, `Top`, pointer, and `TopMix` values.
5. **Pointer comparisons & `assume_comparable` (`cvalue_forward.ml`):**
   - `==`, `!=`, `<`, `<=`, `>`, `>=` across distinct bases, `NULL`, one-past-the-end offsets, zero-sized/weak bases, and `TopMix`.
6. **Backward transfer functions (`cvalue_backward.ml`):**
   - Type-punned `Ival.Float` values flowing into integer backward operators (`backward_binop`, `backward_unop`, `backward_cast`), `backward_cast` across signed/unsigned/float/pointer boundaries, and `backward_binop` for `Mult`/`Shiftlt`/`Div`/`Mod`.
7. **`Int_set` / `Int_interval` promotion boundaries (`ival.ml`):**
   - Cardinality boundary around `small_cardinal = 8` in `join`, `narrow`, `widen`, `mul`, `div`, `c_rem`, `bitwise_*`, and `shift_*`.

---

## 6. `/swarm` Execution Topology & Parallel Workstreams

Design the `/swarm` session with **strict disjoint file ownership** per phase so concurrent `workspace: "share"` workers never produce merge conflicts. The coordinator owns integration, merging worker branches cleanly into the working copy, running phase verification gates, and updating the Swarm Overview (`swarm_pane`).

```text
Phase 0 (Coordinator — Sequential Freeze)
  |-- Build cvalue-rocq:local (cache hit), scaffold cvalue-verified/
  |-- Freeze rocq/CvalTypes.v + rocq/CvalApi.v contract + shims
  v
Phase 1 (3 Parallel Workers — workspace: "share")
  |-- [ival-prover]    rocq/IntSet.v + rocq/IvalUnified.v
  |-- [cval-prover]    rocq/CvalSpec.v + rocq/CvalLattice.v + rocq/CvalPointerArith.v
  |-- [oracle-builder] diff/c99_cvalue_oracle.c + docker/Dockerfile.rocq + shims check
  v
  [Coordinator Merge Gate 1: offline dune build of CvalTypes + IntSet + IvalUnified + CvalSpec + CvalLattice + CvalPointerArith + 4-way gcc/clang C99 oracle compilation]
  v
Phase 2 (3 Parallel Workers — workspace: "share")
  |-- [fwd-bwd-prover]  rocq/CvalForwardBackward.v + rocq/CvalApi.v + rocq/Extract.v
  |-- [compcert-prover] rocq/CvalCompCertBridge.v + rocq/CvalOffsetmapBridge.v
  |-- [diff-hunter]     diff/diff_probe.ml + diff/run_diff.sh (live Frama-C 34.0~beta hunt)
  v
  [Coordinator Merge Gate 2: full dune build + OCaml extraction + live Frama-C diff run -> collect any newly discovered bugs]
  v
Phase 3 (2 Parallel Workers — workspace: "share")
  |-- [witness-prover]  rocq/NegativeWitnesses.v + rocq/verify.sh (final rocq_report.json)
  |-- [qa-auditor]      tests/test_cvalue_verified.py + cvalue-verified/{README.md,TCB_AUDIT.md} + root README.md + pyproject.toml
  v
  [Coordinator Final Gate: offline verify.sh + live run_diff.sh + host pytest/ruff/mypy + FRAMAC_DOCKER_TESTS=1 + optional /upstream-bug-report packaging]
```

### Worker Roster, Ownership, and Done Criteria

| Phase | Worker Name | Workspace | Exclusive File Ownership | Done Looks Like |
| :--- | :--- | :--- | :--- | :--- |
| **0** | `coordinator` | `inherit` | `cvalue-verified/docker/Dockerfile.rocq`, `rocq/dune`, `rocq/dune-project`, `rocq/CvalTypes.v`, `rocq/zarith_shim.ml`, `rocq/float_shim.ml`, `rocq/float_shim_stubs.c` | `cvalue-rocq:local` built; `CvalTypes.v` compiles offline with `IvalVerified` + `FvalVerified` + `OffsetmapVerified`; exact type & `gamma` contracts frozen |
| **1** | `ival-prover` | `share` | `rocq/IntSet.v`, `rocq/IvalUnified.v` | All `Int_set` + unified `Ival` ops (incl. Flocq `B2bits`/`bits2B` reinterpretation & inverse float/int casts) proved `wf` + sound with 0 `Admitted` and 0 custom axioms |
| **1** | `cval-prover` | `share` | `rocq/CvalSpec.v`, `rocq/CvalLattice.v`, `rocq/CvalPointerArith.v` | All `Addresses.Bytes` + `Cvalue.V` ops, pointer arith, `cast_int_to_int` pointer preservation, and `Offsetmap_lattice_with_isotropy.S` bit laws proved with 0 `Admitted` and 0 custom axioms (100% discrete `Closed under the global context`) |
| **1** | `oracle-builder` | `share` | `diff/c99_cvalue_oracle.c` | Compiles cleanly with `-std=c99 -Wall -Wextra -Werror` under `gcc -O2/-O0` and `clang -O2/-O0` in `framac-analysis:latest`; 4-way `cmp` bit-exact across `memcpy` float/int bit reinterpretation, pointer arith/sub/cmp, and scalar casts (>= 10,000 concrete records) |
| **2** | `fwd-bwd-prover` | `share` | `rocq/CvalForwardBackward.v`, `rocq/CvalApi.v`, `rocq/Extract.v` | All `assume_*` alarm guards, forward/backward unop/binop/cast (incl. sound `Mult` & `Shiftlt`) proved; `CvalApi.v` + `Extract.v` extract cleanly to OCaml `5.5.2` with 0 `Obj.magic`, 0 `assert false`, 0 `==`, 0 mutable refs |
| **2** | `compcert-prover` | `share` | `rocq/CvalCompCertBridge.v`, `rocq/CvalOffsetmapBridge.v` | Direct upstream `compcert.common.Values` bridge theorems (0 manual mirrors) + M4 `Offsetmap_core` composition bridge proved with 0 `Admitted` and 0 custom axioms |
| **2** | `diff-hunter` | `share` | `diff/diff_probe.ml`, `diff/run_diff.sh` | Links extracted `Cvalue_core` side-by-side with live `Frama_c_kernel` (`Ival`, `Addresses.Bytes`, `Cvalue.V`, `Cvalue_forward`, `Cvalue_backward`) + verifies 4-way C99 oracle; 0 verified wf/soundness/crash failures; catalogs every Frama-C `34.0~beta` bug witness |
| **3** | `witness-prover` | `share` | `rocq/NegativeWitnesses.v`, `rocq/verify.sh`, `rocq/rocq_report.json` | Formal refutation + fixed-spec theorem for `int_val.ml:549` and every live Frama-C `34.0~beta` bug found in Phase 2; `verify.sh` passes all 6 gates and writes `rocq_report.json` |
| **3** | `qa-auditor` | `share` | `tests/test_cvalue_verified.py`, `cvalue-verified/README.md`, `cvalue-verified/TCB_AUDIT.md`, `README.md`, `pyproject.toml`, `docs/PLAN_CVALUE_VERIFIED.md` | Full host `pytest -n auto`, `ruff check`, `ruff format --check`, `mypy`, and `FRAMAC_DOCKER_TESTS=1` (via `docker cp`) pass with 0 failures; all docs accurate, LF-only, explicit `./`/`../` links, 0 emojis |

---

## 7. Milestone Exit Criteria

| Milestone | Scope | Hard Exit Gate |
| :--- | :--- | :--- |
| **M1: Unified `Ival` + Bit Reinterpretation** | `CvalTypes.v` + `IntSet.v` + `IvalUnified.v` + `c99_cvalue_oracle.c` | Zero `Admitted`, zero custom axioms; 4-way `gcc`/`clang` C99 oracle bit-exact |
| **M2: `Addresses.Bytes` + `Cvalue.V` Core** | `CvalSpec.v` + `CvalLattice.v` + `CvalPointerArith.v` | 100% discrete theorems `Closed under the global context`; `Offsetmap_lattice_with_isotropy.S` laws proved |
| **M3: `Cvalue_forward`/`Cvalue_backward` + Upstream CompCert `3.18` `Values` Bridge** | `CvalForwardBackward.v` + `CvalCompCertBridge.v` + `CvalApi.v` + `Extract.v` + `NegativeWitnesses.v` | Direct upstream `compcert.common.Values` bridge (zero mirrors); `Print Assumptions` clean; `0` verified failures on live Frama-C `34.0~beta` diff + C99 oracle |
| **M4: End-to-End Composition with `Offsetmap_core` + Full QA** | `CvalOffsetmapBridge.v` + `verify.sh` + `test_cvalue_verified.py` + `TCB_AUDIT.md` + `README.md` | Verified `Cvalue_core` plugs soundly into `Offsetmap_core`; all host linters/tests + offline `FRAMAC_DOCKER_TESTS=1` pass across all 4 domains (`ival`, `fval`, `offsetmap`, `cvalue`) |
