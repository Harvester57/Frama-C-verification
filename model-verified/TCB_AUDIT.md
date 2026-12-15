# Trusted Computing Base (TCB) Audit (`Model_core`)

Independent axiom, shim, extraction and C99 oracle audit for the formally verified `Model_core` whole-program memory layer in [`./README.md`](./README.md) (116 exported operations across `Memory_zone`, `Addresses.Bits` / `Locations`, `Lmap_bitwise`, `Lmap` and `Cvalue.Model`).

`Print Assumptions` totals, theorem and lemma counts, LoC and build timing are recorded in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) by [`./rocq/verify.sh`](./rocq/verify.sh). Differential and C99 oracle figures are recorded in [`./diff/diff_report.json`](./diff/diff_report.json) by [`./diff/run_diff.sh`](./diff/run_diff.sh). Both were produced offline (`--network=none`).

---

## 1. Rocq 9.2.0 Proof and Axiom Boundary

### Toolchain and Build

- **Container image:** `model-rocq:local` ([`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)) pinning `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `zarith.1.14`, OCaml `5.5.2`, `dune` and `ocamlfind`. The layers before `LABEL` are byte-identical to [`../cvalue-verified/docker/Dockerfile.rocq`](../cvalue-verified/docker/Dockerfile.rocq) (asserted by [`./tests/test_model_verified.py`](./tests/test_model_verified.py)).
- **Isolated multi-theory dune build:** [`./rocq/verify.sh`](./rocq/verify.sh) stages unmodified copies of `IvalVerified`, `FvalVerified`, `OffsetmapVerified` and `CvalueVerified` (without their `Extract.v` drivers) next to `ModelVerified` in a temporary workspace and builds with `dune build` (`build_time_seconds: 47.974`), so no `.lia.cache` / `.nia.cache` / `.nra.cache` file reaches the repository.
- **Six gates:** `[1/6]` forbidden holes and declarations (comment-stripped, plus ASCII / LF / no-tab checks, and the audited file list must equal the `.v` files on disk), `[2/6]` clean build, `[3/6]` `Print Assumptions` partition, `[4/6]` extraction hygiene, `[5/6]` OCaml compile of the Zarith shim and the extraction plus the `MODEL_CORE` signature and witness smoke tests, `[6/6]` report.
- **Proof holes and custom declarations:** `admitted_count: 0`; zero `Axiom(s)`, `Parameter(s)`, `Conjecture`, `Variable(s)`, `Hypothesis`/`Hypotheses`, `Context` and `Abort` across all 9 `.v` files (gate `[1/6]` and the host test suite).

| Rocq Source File | LoC | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [`./rocq/ModelTypes.v`](./rocq/ModelTypes.v) | 930 | 0 | 43 | Frozen types, `wf`, `gamma`, sorted association maps |
| [`./rocq/MemoryZone.v`](./rocq/MemoryZone.v) | 1,344 | 46 | 55 | `Memory_zone` / `Locations.Zone` |
| [`./rocq/LocationsSpec.v`](./rocq/LocationsSpec.v) | 1,777 | 51 | 77 | `Addresses.Bits`, `Base` validity offsets, `Locations` |
| [`./rocq/LmapBitwise.v`](./rocq/LmapBitwise.v) | 1,916 | 65 | 48 | `Lmap_bitwise` over `lat_ops`, boolean instance |
| [`./rocq/LmapModel.v`](./rocq/LmapModel.v) | 2,447 | 67 | 92 | `Lmap` / `Cvalue.Model` |
| [`./rocq/ModelApi.v`](./rocq/ModelApi.v) | 496 | 39 | 0 | 116-operation extraction API and `api_*_sound` re-exports |
| [`./rocq/ModelCompCertBridge.v`](./rocq/ModelCompCertBridge.v) | 1,176 | 28 | 26 | Upstream CompCert `3.18` multi-block `Mem.mem` bridge |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 1,082 | 31 | 27 | Refutations and fixed specs for the 11 confirmed defects |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 598 | 0 | 0 | `Print Assumptions` (`327/327`) and extraction directives |
| **Total (`9` `.v` files)** | **11,766** | **327** | **368** | **`695` proved statements** |

### Axiom Partition (`Print Assumptions` Audit)

[`./rocq/Extract.v`](./rocq/Extract.v) runs `Print Assumptions` on every top-level `Theorem` of every model file; gate `[3/6]` fails unless the directive set equals the `Theorem` set exactly (`assumptions_checked: 327` = `theorem_count: 327`) and enforces the partition (`zero_custom_axioms: true`, `zero_axioms_core: true`, `unexpected_axioms: []`):

1. **`320` theorems print `Closed under the global context`**: every zone, location, `Lmap_bitwise`, `Lmap` / `Cvalue.Model`, API and negative-witness theorem, and `21` of the `28` CompCert bridge theorems (`Mem.alloc`, `Mem.free`, `Mem.store`, `Mem.storebytes`, `Mem.loadbytes`, `Mem.perm`, `Mem.range_perm`, `Mem.valid_access`, `memcpy`, and the overlap/intersection corollaries).
2. **`7` theorems are `Stdlib.Reals`-only** (`stdlib_reals_only_count: 7`). They are exactly the `Mem.load` corollaries allow-listed by name in [`./rocq/verify.sh`](./rocq/verify.sh); upstream `Memdata.decode_val` has `Mfloat32` / `Mfloat64` branches whose Flocq definitions pull in the standard real-number axioms even though the theorems are about integer chunks:
   1. `ModelCompCertBridge.compcert_load_int32_m_find_sound`
   2. `ModelCompCertBridge.compcert_load_int64_m_find_sound`
   3. `ModelCompCertBridge.compcert_load_int8unsigned_m_find_sound`
   4. `ModelCompCertBridge.compcert_load_int8signed_m_find_sound`
   5. `ModelCompCertBridge.compcert_load_int16unsigned_m_find_sound`
   6. `ModelCompCertBridge.compcert_load_int16signed_m_find_sound`
   7. `ModelCompCertBridge.compcert_load_bool_m_find_sound`
3. **The 4 allowed axioms** (`allowed_stdlib_reals_axioms`), and nothing else, may appear in those 7 blocks:
   1. `ClassicalDedekindReals.sig_forall_dec`
   2. `ClassicalDedekindReals.sig_not_dec`
   3. `Classical_Prop.classic`
   4. `FunctionalExtensionality.functional_extensionality_dep`

Any other theorem depending on any axiom, or any axiom outside this list, fails the gate.

### Upstream CompCert 3.18 Bridge

[`./rocq/ModelCompCertBridge.v`](./rocq/ModelCompCertBridge.v) (`28` Theorems, `26` Lemmas) imports `compcert.common.Memory`, `compcert.common.Memdata`, `compcert.common.Values` and `compcert.lib.Integers` directly (`mode: upstream_coq_compcert_3_18_memory_multiblock`, zero manual mirrors). It relates a multi-block `Mem.mem` to the concrete `cstate` and proves `Model_core` sound for `Mem.alloc` (`m_add_base`), `Mem.free` (`m_remove_base`), `Mem.store` / `Mem.storebytes` (`m_add_binding`, big- and little-endian), `Mem.load` / `Mem.loadbytes` (`m_find`, including the `Undef` and `Fragment` flags), `memcpy` (`m_copy_offsetmap` + `m_paste_offsetmap`), and `Mem.perm` / `Mem.range_perm` / `Mem.valid_access` against `loc_is_valid` and `loc_valid_part`, plus byte-level corollaries for `loc_overlaps` and `z_valid_intersects`.

### Negative Witnesses

[`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) encodes each faulty Frama-C `34.0~beta` algorithm and proves it violates the specification the fixed operation satisfies. Its header lists one `WITNESS <id> diff=<diff_report id>` line per defect; the host tests assert that this list, `negative_witnesses` in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (`11` entries, all `refuted`) and the `bug_*` ids of [`./diff/diff_report.json`](./diff/diff_report.json) are the same set, and that every theorem named in `negative_witness_details` exists. All `31` of its theorems print `Closed under the global context` (its `27` lemmas are helpers and, like every lemma, are not separately audited).

---

## 2. OCaml Extraction and Shim Audit

### Extracted Code Hygiene

- **Size:** [`./rocq/extracted/model_core_rocq.ml`](./rocq/extracted/model_core_rocq.ml) `5,373` LoC + [`./rocq/extracted/model_core_rocq.mli`](./rocq/extracted/model_core_rocq.mli) `1,374` LoC.
- **Zero unsafe constructs:** `0` `Obj.magic` (`zero_obj_magic: true`), `0` `assert false` (`zero_assert_false: true`), `0` `==` (`zero_physical_equality: true`), `0` `ref` / `:=` / `mutable` (`zero_mutable_refs: true`); enforced in gate `[4/6]` and again by the host tests on the comment-stripped code.
- **Non-dependent types only:** every exported type is a plain inductive or record, so no `Obj.magic` coercion is generated. The extracted `.mli` contains the aliases `type base_id0 = base_id` and `type base_set0 = base_set` (`ModelTypes.v` defines `base_id` and `base_set` as `CvalTypes.base_id` and `CvalTypes.base_set`); they are transparent synonyms and add no trusted code.
- **Operation count:** `api_exported_ops` is extracted as the binary literal `z_2p (z_2p (z_2p1 (z_2p (z_2p1 (z_2p1 z_one)))))` = `116`; the host tests decode it and check that it equals the number of `val api_*` declarations in the `.mli` (excluding the constant itself), `exported_operations_count` in the Rocq report, and `api_exported_ops` / `ops_tested` in the diff report, and that [`./diff/diff_probe.ml`](./diff/diff_probe.ml) sweeps every one of them.
- **Compile-time check:** `ocamlfind ocamlopt -package zarith` on OCaml `5.5.2` (`ocaml_compile_ok: true`, `signature_check_ok: true`).

### Symbol-by-Symbol Audit of [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (121 LoC)

The shim is byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) (host test `test_shim_parity_with_fval_verified`). Exactly **`23` `Zarith_shim.*` symbols** are referenced by the extracted `.ml` (counted with `grep -o "Zarith_shim\.[a-z_0-9]*"`), all pure and total over `Z.t`:

| Extracted Symbol(s) | Shim Implementation | Rocq Semantics |
| :--- | :--- | :--- |
| `z` | `type z = Z.t` | Arbitrary-precision integer (no machine-word overflow) |
| `z_zero`, `z_one`, `z_2p`, `z_2p1` | `Z.zero`, `Z.one`, `Z.shift_left p 1`, `2*p + 1` | Constants and binary `positive` constructors (`xO` / `xI`) |
| `z_pos_case`, `z_case` | Parity / sign case eliminators on `Z.t` | Exact eliminators for `positive` and `Z` |
| `z_pred_double` | `Z.pred (Z.shift_left a 1)` | `Pos.pred_double` / `Z.pred_double` |
| `z_add`, `z_sub`, `z_mul`, `z_opp`, `z_abs`, `z_min`, `z_max` | `Z.add`, `Z.sub`, `Z.mul`, `Z.neg`, `Z.abs`, `Z.min`, `Z.max` | Exact ring and order operations |
| `z_eqb`, `z_leb`, `z_ltb` | `Z.equal`, `Z.leq`, `Z.lt` | Exact comparisons |
| `z_fdiv`, `z_fmod` | Floor division totalized at `b = 0` (`0`, and `a` for the modulus) | Rocq `Z.div` / `Z.modulo` |
| `z_gcd` | Non-negative `Z.abs (Z.gcd a b)`, `0` on `(0, 0)` | Rocq `Z.gcd` |
| `z_pow` | `Z.pow a (Z.to_int b)`, `0` for `b < 0` | Rocq `Z.pow`; called only as `2^w` with `w` the width of an extracted bit slice (`stop - start + 1`, guarded by `stop < size`) and as `2^sh` with `sh` a positive bit-shift amount in `vou_shift_bits`, so `Z.to_int` stays in range in practice |
| `z_shiftr` | `Z.shift_right` with an overflow-safe fallback for huge `b`, `Z.shift_left` for `b < 0` | Rocq `Z.shiftr` |

No `Float_shim` symbol, no C stub and no unsafe primitive is referenced.

### TCB Tradeoff vs. `CvalueVerified`

[`../cvalue-verified/TCB_AUDIT.md`](../cvalue-verified/TCB_AUDIT.md) trusts a `607`-LoC shim layer: `zarith_shim.ml` plus `float_shim.ml` and the C stubs `float_shim_stubs.c` (`fesetround`, `-frounding-math`, `volatile` barriers). `Model_core` trusts only the `121`-LoC `zarith_shim.ml` (`23` symbols), because its stored values are the scalar `V_Or_Uninitialized` offsetmaps of `OffsetmapVerified` and no float operation is extracted. The price is the documented deviation in [`./README.md`](./README.md): memory contents are pointer-free and float-free (no full `Cvalue.V`), so the float-shim TCB is not exercised by this domain at all.

### Trusted Toolchain

The Rocq `9.2.0` kernel and extractor, upstream `coq-compcert.3.18` (`compcert.common.{Memory,Memdata,Values}`, `compcert.lib.Integers`), Flocq `4.2.2` (only through CompCert's float definitions, in the 7 `Mem.load` corollaries), OCaml `5.5.2`, Zarith `1.14` / GMP, and the four sibling theories (themselves audited in their own `TCB_AUDIT.md` / `COMPARISON.md`).

### Frama-C-Facing Surface and Native Paths

The fork links `model_core_rocq.ml`, extracted by [`./rocq/Extract.v`](./rocq/Extract.v) from the operations called by `base.ml`, `cvalue.ml`, `locations.ml`, `offsetmap.ml`, `lmap.ml`, and `lmap_bitwise.ml`; the differential harness links `model_diff_rocq.ml`, extracted by [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) under identical directives, and [`./rocq/verify.sh`](./rocq/verify.sh) verifies block parity between the two modules. Remaining upstream-dictated native paths in the fork adapters are documented in [`./README.md`](./README.md#what-frama-c-links-and-what-the-harness-links): `Hptmap` tree traversals and persistent-cache combinators around per-base core calls in `lmap.ml` and `lmap_bitwise.ml`, and the equal-argument shortcut and validity guards in `offsetmap.ml` (`Make_bitwise.join`, `Make_bitwise.add_binding_intervals`).

---

## 3. C99 Multi-Object Ground-Truth Oracle Audit

[`./diff/c99_model_oracle.c`](./diff/c99_model_oracle.c) (`1,262` LoC) executes strictly UB-free C99 memory operations over several objects at once (globals, locals, heap blocks) and prints a trace of every effect (`B` declare, `W` write, `C` `memcpy`, `M` `memmove`, `F` free) and every observed result (`R` little-endian load or `U` for uninitialized bytes, `P` byte-range overlap class). [`./diff/diff_probe.ml`](./diff/diff_probe.ml) replays each trace on `Model_core` (one base per C object, singleton abstract values) and on Frama-C's `Cvalue.Model`, and checks containment of every concrete result.

- **Four-way cross-check ([`./diff/run_diff.sh`](./diff/run_diff.sh)):** `gcc` and `clang`, each at `-std=c99 -O2` and `-O0` with `-Wall -Wextra -Werror`; the four outputs must be byte-identical (`cmp`).
- **UB hygiene (from the oracle's own header):** values are read only through `unsigned char` or when every byte is initialized (a shadow map tracks initialized bytes); every access is bounds- and liveness-checked; freed objects are never accessed or compared; struct padding is never read; the trace never depends on host endianness or pointer values.
- **Coverage (`55,230` records, `220,920` checks, `0.822s`):**

| Tag | Records | Checks | `Model_core` Failures | Frama-C Failures |
| :--- | ---: | ---: | ---: | ---: |
| `alias_check` | 4,380 | 17,520 | 0 | 489 |
| `array_rw` | 14,916 | 59,664 | 0 | 0 |
| `free_realloc` | 4,265 | 17,060 | 0 | 0 |
| `memcpy_cross` | 3,200 | 12,800 | 0 | 0 |
| `memmove_overlap` | 4,554 | 18,216 | 0 | 0 |
| `multi_alloc` | 5,261 | 21,044 | 0 | 0 |
| `partial_overwrite` | 3,000 | 12,000 | 0 | 0 |
| `scalar_rw` | 2,958 | 11,832 | 0 | 0 |
| `struct_rw` | 9,696 | 38,784 | 0 | 0 |
| `uninit_read` | 3,000 | 12,000 | 0 | 0 |

- **Result:** `model_core_failures: 0`. All `489` Frama-C failures are `Locations.overlaps ~partial:true` answers on byte ranges with the same base and offset (`framac_overlap_failures_same_base_offset: 489`, `framac_overlap_failures_other: 0`), the concrete counterpart of `bug_locations_overlaps_partial_prefix`.
- **Oracle independence:** the probe decides soundness from the concrete trace and from independent point-set semantics; it never calls the extracted `Model_core` code to decide whether a result is sound.
