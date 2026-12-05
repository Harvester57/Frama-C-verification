# Formally Verified `Offsetmap_core` Prototype (Rocq 9.2 + Upstream CompCert 3.18 Bridge + C99 Byte-Memory Oracle)

Isolated formal verification prototype implementing and proving Frama-C's bit-level periodic memory-slice abstract domain (`Int_Intervals`, `Tr_offset`, `V_Or_Uninitialized`, and `Offsetmap` / `Cvalue.V_Offsetmap` — **66 exported operations** across both little-endian and big-endian layouts) in **Rocq 9.2.0** with **zero custom axioms** (`174/181` audited top-level theorems `Closed under the global context`, including 100% of all `155` core and negative-witness theorems plus `19` discrete CompCert bridge theorems, and `7` upstream `Mem.load` theorems `Stdlib.Reals`-only), linking directly to upstream **CompCert `3.18`** (`compcert.common.Memdata`, `compcert.common.Memory`, `compcert.common.Values`, `compcert.lib.Integers`) with zero manual CompCert mirrors, extracting directly to native **OCaml 5.5.2** with an audited Zarith shim, and validating against live **Frama-C 34.0~beta** plus a real C99 `gcc`/`clang` byte-memory ground-truth oracle — with zero modifications to Frama-C itself.

---

## File Index

- **Rocq 9.2 + CompCert 3.18 Verification Image:** [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) (`offsetmap-rocq:local`: Rocq `9.2.0`, `rocq-stdlib 9.2.0`, Flocq `4.2.2`, `coq-compcert 3.18`, OCaml `5.5.2`, Zarith `1.14`, `dune`, `ocamlfind`)
- **Rocq Formalization & Proofs (13,147 LoC, 13 `.v` files):**
  - [`./rocq/dune`](./rocq/dune), [`./rocq/dune-project`](./rocq/dune-project) — isolated dune Rocq theory configuration (`OffsetmapVerified`)
  - [`./rocq/BitVal.v`](./rocq/BitVal.v) — concrete bit/word/memory model (`cbit`, `cword`, `mem`), congruence-interval input `ival_in`, endianness-parameterized `Z.testbit` encoding (`bit_pos`, `cword_of_Z`), bit-slice reads/writes, shifting, and disjoint-bit merging (`529` LoC, `40` Lemmas)
  - [`./rocq/IntIntervals.v`](./rocq/IntIntervals.v) — canonical coalesced bit-interval sets (`IItvBot | IItvTop | IItvList`) with wf, soundness, and finite completeness across all 15 operations (`995` LoC, `23` Theorems, `34` Lemmas)
  - [`./rocq/TrOffset.v`](./rocq/TrOffset.v) — `base_validity` and `tr_offset` (`TrInvalid | TrSet | TrInterval | TrOverlap`), `is_weak_validity`, `size_from_validity`, and `trim_by_validity` (`317` LoC, `9` Theorems, `2` Lemmas)
  - [`./rocq/VOrUninit.v`](./rocq/VOrUninit.v) — bit-level `V_Or_Uninitialized` lattice with explicit `{ v_init; v_esc }` flags, isotropic/non-isotropic concretization, bit extraction/shift/merge, `narrow_reinterpret`, fixed flag-preserving `widen`, and determinateness reductions (`2,603` LoC, `48` Theorems, `47` Lemmas)
  - [`./rocq/OffsetmapSpec.v`](./rocq/OffsetmapSpec.v) — canonical contiguous periodic slice list representation (`slice`, `offsetmap`), `wf_offsetmap`, `gamma_offsetmap`, constructors, and shape predicates (`866` LoC, `13` Theorems, `32` Lemmas)
  - [`./rocq/OffsetmapLattice.v`](./rocq/OffsetmapLattice.v) — `om_is_included`, `om_join`, `om_narrow`, `om_narrow_reinterpret`, `om_widen`, and `om_map_on_values` (`2,562` LoC, `20` Theorems, `40` Lemmas)
  - [`./rocq/OffsetmapRead.v`](./rocq/OffsetmapRead.v) — `om_find` (`conflate_bottom` true/false), `om_find_single`, `om_find_imprecise`, and `om_find_imprecise_everywhere` (`918` LoC, `10` Theorems, `25` Lemmas)
  - [`./rocq/OffsetmapWrite.v`](./rocq/OffsetmapWrite.v) — `om_add` (fixing weak isotropic partial-overwrite unsoundness), `om_update`, `om_update_under` (fixing `TrOverlap` over-approximation), and `om_update_imprecise_everywhere` (`1,274` LoC, `14` Theorems, `18` Lemmas)
  - [`./rocq/OffsetmapSlice.v`](./rocq/OffsetmapSlice.v) — `om_copy_slice` and `om_paste_slice` (fixing `Ival.bottom` crash and `VInvalid`/`size = 0` inconsistency) (`636` LoC, `6` Theorems, `11` Lemmas)
  - [`./rocq/OffsetmapApi.v`](./rocq/OffsetmapApi.v) — unified 66-operation extraction API over clean non-dependent types (`200` LoC, `3` Theorems)
  - [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) — formal refutations of all 4 confirmed live Frama-C `34.0~beta` bugs paired with fixed-spec proofs (`475` LoC, `9` Theorems)
  - [`./rocq/OffsetmapCompCertBridge.v`](./rocq/OffsetmapCompCertBridge.v) — direct end-to-end upstream CompCert `3.18` (`compcert.common.Memdata`, `compcert.common.Memory`, `compcert.common.Values`, `compcert.lib.Integers`) C99 byte-memory soundness bridge (`Mem.alloc`, `Mem.store -> om_update`, `Mem.loadbytes`/`Mem.load -> om_find`, `Mem.loadbytes`+`Mem.storebytes -> om_copy_slice`+`om_paste_slice`, and `Undef`/`Fragment` propagation across reads, copies, and joins; zero manual CompCert mirrors) (`1,373` LoC, `26` Theorems, `41` Lemmas)
  - [`./rocq/Extract.v`](./rocq/Extract.v) — `Print Assumptions` audit on all `181` top-level theorems + native OCaml/Zarith extraction directives (`399` LoC)
- **Audited Shim, Extracted OCaml & Verification Driver:**
  - [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC)
  - [`./rocq/extracted/offsetmap_core_rocq.ml`](./rocq/extracted/offsetmap_core_rocq.ml) (`2,460` LoC), [`./rocq/extracted/offsetmap_core_rocq.mli`](./rocq/extracted/offsetmap_core_rocq.mli) (`469` LoC)
  - [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json)
- **Differential Harness & Real C99 Byte-Memory Oracle:**
  - [`./diff/c99_mem_oracle.c`](./diff/c99_mem_oracle.c) (`638` LoC), [`./diff/diff_probe.ml`](./diff/diff_probe.ml) (`2,820` LoC), [`./diff/run_diff.sh`](./diff/run_diff.sh) (`103` LoC), [`./diff/diff_report.json`](./diff/diff_report.json)
- **Trusted Computing Base Audit & Precision Report:** [`./TCB_AUDIT.md`](./TCB_AUDIT.md)
- **Host & Docker Test Suite:** [`./tests/test_offsetmap_verified.py`](./tests/test_offsetmap_verified.py)
- **Reference Frama-C Container:** `framac-analysis:latest` (override via `FRAMAC_IMAGE`; Frama-C `34.0~beta`, OCaml `5.5.2`, Zarith `1.14`, GCC `14.2.0`, Clang `19.1.7`)

---

## Scope (66 Exported `OFFSETMAP_CORE` Operations)

The extracted [`./rocq/extracted/offsetmap_core_rocq.ml`](./rocq/extracted/offsetmap_core_rocq.ml) implements the pure 66-operation `OFFSETMAP_CORE` OCaml signature (zero `Obj.magic`, zero `assert false`, zero physical equality `==`, zero mutable references):

- **`Int_Intervals` (15):** `itv_bottom`, `itv_top`, `itv_is_top`, `itv_is_bottom`, `itv_mem`, `itv_inject_bounds`, `itv_inject_list`, `itv_is_included`, `itv_intersects`, `itv_join`, `itv_narrow`, `itv_diff`, `itv_project_singleton`, `itv_from_ival_size`, `itv_from_ival_size_under`
- **`Tr_offset` (3):** `is_weak_validity`, `size_from_validity`, `trim_by_validity`
- **`V_Or_Uninitialized` (23):** `vou_bottom`, `vou_uninitialized`, `vou_zero`, `vou_top`, `vou_singleton`, `vou_of_ival`, `vou_is_bottom`, `vou_is_isotropic`, `vou_topify`, `vou_anisotropic_cast`, `vou_extract_bits`, `vou_shift_bits`, `vou_merge_distinct_bits`, `vou_merge_neutral_element`, `vou_is_included`, `vou_join`, `vou_narrow`, `vou_narrow_reinterpret`, `vou_widen`, `vou_cardinal_zero_or_one`, `vou_reduce_by_initializedness`, `vou_reduce_by_danglingness`, `vou_remove_indeterminateness`
- **`Offsetmap` (25):** `om_empty`, `om_create`, `om_create_isotropic`, `om_size`, `om_bounds`, `om_is_single_interval`, `om_single_interval_value`, `om_is_same_value`, `om_cardinal_zero_or_one`, `om_is_included`, `om_join`, `om_narrow`, `om_narrow_reinterpret`, `om_widen`, `om_map_on_values`, `om_find`, `om_find_single`, `om_find_imprecise`, `om_find_imprecise_everywhere`, `om_add`, `om_update`, `om_update_under`, `om_update_imprecise_everywhere`, `om_copy_slice`, `om_paste_slice`

---

## Summary of Verified Results

All metrics below are taken verbatim from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json), produced offline (`--network=none`) inside `offsetmap-rocq:local` and `framac-analysis:latest`:

| Verification Layer | Result | Key Metric |
| :--- | :--- | :--- |
| **Rocq 9.2.0 Proof Suite** | PASS | `471` proved statements (`181` Theorems + `290` Lemmas) across `13,147` Rocq LoC (`13` `.v` files); clean isolated dune build + extraction in `31.837s`; **`0` `Admitted`**, **`0` custom axioms** (`zero_custom_axioms: true`, `zero_axioms_core: true`) |
| **Upstream CompCert `3.18` `Memdata` & `Memory` Bridge** | PASS | `26` bridge theorems + `41` bridge lemmas in [`./rocq/OffsetmapCompCertBridge.v`](./rocq/OffsetmapCompCertBridge.v) importing upstream `compcert.common.{Memdata,Memory,Values}` & `compcert.lib.Integers` directly across all 7 chunks (`Mbool`, `Mint8signed/unsigned`, `Mint16signed/unsigned`, `Mint32`, `Mint64`) and both endiannesses (`little_endian`, `big_endian`), `0` manual mirrors, `0` custom axioms |
| **`Print Assumptions` Axiom Audit** | PASS | `181` top-level theorems audited: **`174` `Closed under the global context`** (`155/155` core + negative-witness theorems + `19` discrete CompCert `Mem.alloc`/`Mem.store`/`Mem.loadbytes`/`Mem.storebytes`/`Undef`/`Fragment` bridge theorems) + **`7` `Stdlib.Reals`-only** (upstream CompCert `Mem.load`/`decode_val` float branches; 4 standard axioms only), `unexpected_axioms: []` |
| **Extraction & Native OCaml 5.5.2 Build** | PASS | `extracted/offsetmap_core_rocq.ml` (`2,460` LoC) + `.mli` (`469` LoC); **`0` `Obj.magic`**, **`0` `assert false`**, **`0` `==`**, **`0` mutable refs**; compiles cleanly against `zarith_shim.ml` (`121` LoC, `23` referenced symbols) and passes full 66-op `OFFSETMAP_CORE` signature & smoke check (`ocaml_compile_ok: true`, `signature_check_ok: true`) |
| **Differential Probe vs. Live Frama-C 34.0~beta** | PASS | `66` ops, `11,534` cases (`0.213s`, `seed=42`, `random_cases=150`): **`Offsetmap_core` has `0` wf, `0` soundness, `0` crashes**; Frama-C `34.0~beta` has **`220` soundness failures** (`vou_widen`: `212`, `om_add`: `5`, `om_update_under`: `3`) and **`9` fatal crashes** (`om_paste_slice`: `9`); `44/66` ops 100% equal (`10,267` equal, `356` `Offsetmap_core` tighter, `545` Frama-C tighter, `137` incomparable, `229` skipped unsound) |
| **Real C99 `gcc`/`clang` Byte-Memory Oracle** | PASS | `7,671` concrete C99 byte-memory records agree bit-for-bit (`cmp`) across `gcc -O2/-O0` and `clang -O2/-O0` (`-std=c99 -Wall -Wextra -Werror`); **`37,948` checks** against `Offsetmap_core` in `0.156s` with **`0` failures** |

---

## Four Frama-C 34.0~beta Offsetmap Bugs Formally Refuted & Fixed

All four live defects in Frama-C `34.0~beta` (`offsetmap.ml` and `cvalue.ml`) — including a **newly discovered 4th live soundness bug** (`bug_update_itv_isotropic`) surfaced by our differential probe — are formally refuted in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (every refutation and fixed-spec theorem prints `Closed under the global context` with zero axioms) and reproduced live against `Frama_c_kernel` while fixed in `Offsetmap_core` inside [`./diff/diff_probe.ml`](./diff/diff_probe.ml):

1. **`bug_paste_slice_bottom` (`offsetmap.ml:2022-2023` & `2019`, fatal crash + `Base.Invalid` inconsistency):**
   - **Defect:** `V_Offsetmap.paste_slice` evaluates `Ival.min_max_r_mod offsets` unconditionally before checking emptiness, crashing with unhandled `Frama_c_kernel_base.Abstract_interp.Error_Bottom` when `offsets = Ival.bottom`. In addition, line `2019` checks `size = 0` before `validity = Base.Invalid`, returning `` `Value dst `` instead of `` `Bottom `` (disagreeing with `V_Offsetmap.update`).
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_paste_slice_bottom`, `NegativeWitnesses.refute_buggy_paste_slice_invalid_zero`, and `fixed_paste_slice_satisfies_spec`.
   - **Live reproduction (`diff_report.json`):** Frama-C `34.0~beta` crashes on `9` `om_paste_slice` cases (`CRASH(Frama_c_kernel_base.Abstract_interp.Error_Bottom)`); `Offsetmap_core` returns `Bottom` cleanly (`0` crashes).
2. **`bug_update_under_overlap` (`offsetmap.ml:1795, 1878-1889`, under-approximation unsoundness):**
   - **Defect:** `update_aux_tr_offsets_approximates` returns `false` for `Tr_offset.Overlap`, so `V_Offsetmap.update_under` calls `V.topify_with_origin` and overwrites `dst` with `[--..--]` (`Top_int`), violating `update_under`'s contract to leave `m` unchanged whenever over-approximation would occur.
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_update_under_overlap` and `fixed_update_under_satisfies_spec`.
   - **Live reproduction (`diff_report.json`):** On `update_under` with `validity = Known (0, 71)`, `offsets = [0..64]0%4`, `size = 8`, Frama-C `34.0~beta` overwrites `[0..71]` with `init_noesc(Top)` (`3` soundness failures across the sweep), whereas `Offsetmap_core` preserves `[[0..71]:(0,1,init_noesc({0}))]`.
3. **`bug_v_or_uninit_widen` (`cvalue.ml:714-715`, widening flag-dropping unsoundness):**
   - **Defect:** `V_Or_Uninitialized.widen t1 t2` copies `get_flags t2` verbatim instead of joining `t1` and `t2`'s `uninitialized`/`escaping` flags, dropping `t1`'s indeterminateness whenever `t1` is not included in `t2` and violating `join v1 v2 <= widen v1 v2`.
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_v_or_uninit_widen` and `fixed_v_or_uninit_widen_satisfies_spec`.
   - **Live reproduction (`diff_report.json`):** On `widen (C_uninit_noesc {0}) (C_init_noesc {1})`, Frama-C `34.0~beta` returns `init_noesc([1..1]0%1)` (`212` soundness failures across the sweep), whereas `Offsetmap_core` returns `uninit_noesc([0..--]0%1)`.
4. **`bug_update_itv_isotropic` (`offsetmap.ml:1666, 1683`, newly discovered weak isotropic partial-overwrite unsoundness):**
   - **Defect:** In `update_itv_with_rem` (weak updates, `exact = false`, `once = false`), Frama-C computes `new_node_size = write_max - new_offset` (off-by-one: `length - 1`) and skips topification whenever `v_is_isotropic && size > new_node_size`, keeping the existing non-isotropic slice `(r_node, m_node)` with `V.join old_v new_v`. A multi-offset weak write of an isotropic value (e.g., 8-bit `{0}`) can partially overwrite bits of an adjacent non-isotropic slice (`[4..11] -> {255}`), producing mixed concrete bit patterns (`240 = 0xF0` in LE / `15 = 0x0F` in BE) not in `{0; 255}`.
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_update_itv_isotropic` and `fixed_update_itv_isotropic_satisfies_spec`.
   - **Live reproduction (`diff_report.json`):** On a 16-bit map `[0..3]->{0}, [4..11]->{255}, [12..15]->{0}` weakly updated over `[0..15]` with 8-bit `{0}`, Frama-C `34.0~beta` returns `init_noesc([0..255]0%255)` at offset `4` (unsoundly dropping `240 = 0xF0`; `5` soundness failures across the sweep), whereas `Offsetmap_core` soundly topifies to `init_noesc(Top)`.

---

## Reproducible Commands (Windows PowerShell)

### 1. Build the Rocq 9.2 + CompCert 3.18 Verification Image (One-Time)

```powershell
docker build -f offsetmap-verified/docker/Dockerfile.rocq -t offsetmap-rocq:local offsetmap-verified
```

### 2. Re-Run Rocq Proofs, `Print Assumptions` Audit & OCaml Extraction (Offline)

```powershell
docker run --rm --network=none `
  -v "${PWD}/offsetmap-verified/rocq:/work" `
  --entrypoint bash offsetmap-rocq:local -lc "cd /work && bash verify.sh"
```

### 3. Re-Run 66-Op Differential Harness + Real C99 `gcc`/`clang` Oracle vs. Live Frama-C (Offline)

```powershell
docker run --rm --network=none `
  -v "${PWD}/offsetmap-verified:/workspace" `
  framac-analysis:latest "bash /workspace/diff/run_diff.sh"
```

### 4. Run Host Unit Tests, Linters & Offline Docker Integration Tests

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest offsetmap-verified/tests -n auto
python -m ruff check offsetmap-verified/tests
python -m ruff format --check offsetmap-verified/tests
python -m mypy offsetmap-verified/tests

# Full Docker integration suite (re-runs offline Rocq verify.sh and live Frama-C diff/run_diff.sh):
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest offsetmap-verified/tests -n 2
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for the complete Trusted Computing Base audit, symbol-by-symbol `zarith_shim.ml` review, 66-op precision comparison against live Frama-C `34.0~beta`, and real C99 `gcc`/`clang` byte-memory oracle audit.
