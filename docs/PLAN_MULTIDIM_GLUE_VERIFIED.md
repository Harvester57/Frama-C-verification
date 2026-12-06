# Plan: `MultidimGlue_core` (`multidim-glue-verified/`)

This document specifies the design, proof obligations, CompCert `3.18` bridge, OCaml extraction boundary, and live differential verification plan for `MultidimGlue_core`, the isolated layered verification stage covering the Eva glue layer around [`../multidim-verified/`](../multidim-verified/).

---

## 1. Scope and Isolation Contract

- **Branch / Worktree:** `feat/multidim-glue-verified` in `../Frama-C-Verification-multidim-glue`, branched from `main`.
- **Read-only composition:** Imports the six sibling Rocq theories `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`, and `MultidimVerified` without modifying any sibling directory, root `README.md`, or root `pyproject.toml`.
- **Upstream target:** Frama-C `34.0~beta` (`framac-analysis:latest`), `/home/opam/.opam/5.5/lib/frama-c-eva/core/domains/multidim/`:
  - `cell_oracle.ml` / `.mli` and `Bound.of_exp` / `Bound.linearity` in `segmentation.ml`
  - `cell_location.ml` / `.mli` and `Abstract_offset.add_index` in `abstract_offset.ml`
  - `cell_memory.ml` / `.mli` (`Make_Generic_Memory`, `Make_Generic_Domain`, `BaseModel`)
  - `multidim.ml` / `.mli`

---

## 2. Upstream Glue Audit Summary

Inspecting the upstream glue files confirmed all 8 previously catalogued glue/guard defects (`#25`–`#31` and `oracle_addrof_crash`) plus 1 latent lattice-invariant defect:

| Stem | Class | Upstream Location | Root Cause | Verified Fix in `MultidimGlue_core` |
| :--- | :--- | :--- | :--- | :--- |
| `bound_unsigned_wrap` | `bug` (`#26`) | `segmentation.ml:166-184` | `Bound.of_exp` ignores unsigned modulo wraparound | `guard_no_wrap` + `bound_of_exp_guarded` |
| `incr_unsigned_wrap` | `bug` (`#27`) | `cell_memory.ml:234-249` | `update_var_references` shifts bounds on wrapping unsigned `i++`/`i--` | `guard_no_wrap` + `incr_of_exp_guarded` |
| `add_index_out_of_range` | `bug` (`#29`) | `abstract_offset.ml:96-115` | `add_index` skips inner-array range check for pointer indexing | `ao_in_bounds` + `add_index_checked` |
| `copy_loses_referers` | `bug` (`#25`) | `cell_memory.ml:310-343,626-637` | `replace`/`write'` omits bound variables of copied `src` from destination referers | `cm_replace` calls `cm_register_mem_vars` |
| `scope_drops_referers` | `bug` (`#28`) | `cell_memory.ml:212-217,741-747` | `set_tracking` uses `inter_with_shape`, dropping untracked bound-variable referers | `cm_set_tracking` retains `(tm_top, refs)` for untracked variables |
| `memexec_stale_bounds` | `bug` (`#31`) | `cell_memory.ml:446-452,774-780` | `overwrite`/`reuse` restores callee bases without invalidating caller symbolic bounds | `cm_overwrite` invalidates `modified_bases` via `cm_update_var_references None` |
| `linearity_addrof` | `bug` (`#30`) | `segmentation.ml:137-160` | `Bound.linearity` returns `0` on `AddrOf`/`StartOf` without inspecting index subexpressions | `be_linearity` inspects `AddrOf`/`StartOf` index subexpressions |
| `oracle_addrof_crash` | `bug` | `cell_oracle.ml:42-45` | `default_oracle` calls `Self.fatal` on `AddrOf`/`StartOf` | Total `co_eval_exp` returning `IvalSpec.top` on unsupported nodes |
| `narrow_drops_referers` | `design` | `cell_memory.ml:73,395-401` | `narrow` keeps `v1` on shared keys, dropping `r2` while retaining `m2`-only array bases | `cm_narrow` unions referer sets across both operands |

---

## 3. Rocq Module Architecture (`multidim-glue-verified/rocq/`)

1. **`BoundExp.v`**: Linear C index expression AST (`bexp`) with integer widths/signedness (`ityp`), total and sound oracle (`co_eval_exp`), sound variable-dependency and linearity extraction (`be_vars`, `be_linearity`), and exported unsigned-wraparound guards (`guard_no_wrap`, `bound_of_exp_guarded`, `incr_of_exp_guarded`).
2. **`CellLocation.v`**: Multi-base abstract location map (`cloc`), checked inner-array pointer indexing (`ao_in_bounds`, `add_index_checked`), lvalue and pointer-offset translation (`cloc_of_var`, `cloc_append_offset_checked`, `cloc_of_lval_var`, `cloc_of_lval_mem`), singleton and reference extraction.
3. **`CellMemory.v`**: Multi-base memory map paired with referer sets and optional tracking set (`cm_state`), recursive bound-variable collector (`mem_vars`), referer-set invariant (`ref_inv`), multi-base concretization (`gamma_cm`), and verified operations (`cm_get`, `cm_extract`, `cm_set`, `cm_replace`, `cm_erase`, `cm_reinforce`, `cm_remove`, `cm_set_tracking`, `cm_is_included`, `cm_join`, `cm_widen`, `cm_narrow`, `cm_overwrite`, `cm_segmentation_hint`).
4. **`MultidimDomain.v`**: Eva domain transfer entrypoints (`dom_assign`, `dom_assume`, `dom_start_call`, `dom_finalize_call`, `dom_enter_scope`, `dom_leave_scope`, `dom_array_partition`, `dom_eva_domain_scope`, `dom_memexec_reuse`), proving `ref_inv` preservation and `gamma_cm` soundness across every transfer.
5. **`MultidimGlueApi.v`**: Non-dependent extraction interface (`api_glue_*`) exposing all verified glue operations without proof arguments.
6. **`MultidimGlueCompCertBridge.v`**: Direct imports of upstream `compcert.common.Memory` and `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` (zero manual mirrors) linking multi-base Clight states, struct copy + bound mutation, checked pointer indexing, unsigned wraparound guards, and scope/memexec preservation.
7. **`NegativeWitnesses.v`**: Upgraded refutation and positive-fix theorems stated directly on the real `MultidimGlue_core` types and exported operations for all 8 live glue/guard defects plus `narrow_drops_referers`.
8. **`Extract.v`**: Strict `Print Assumptions` audit over every theorem and OCaml extraction to [`../multidim-glue-verified/rocq/extracted/multidim_glue_rocq.ml`](../multidim-glue-verified/rocq/extracted/multidim_glue_rocq.ml) and `.mli`.

---

## 4. Verification, Extraction, and Differential Gates

- **Docker Track B image:** [`../multidim-glue-verified/docker/Dockerfile.rocq`](../multidim-glue-verified/docker/Dockerfile.rocq) (`multidim-glue-rocq:local`), sharing byte-identical `RUN` layers before `LABEL` with sibling domains.
- **Offline execution:** Always `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f`.
- **6-gate `rocq/verify.sh`:** Source hygiene (zero `Admitted`, zero custom axioms, ASCII/LF, zero solver caches, byte-identical `zarith_shim.ml`), clean multi-theory `dune build` over all 7 theories, `Print Assumptions` 3-class audit, extraction hygiene (zero `Obj.magic`, `assert false`, `==`, mutable refs), OCaml compile + smoke test, and negative-witness / diff-report cross-check writing `rocq/rocq_report.json`.
- **Live differential probe (`diff/`):** 4-way C99 oracle (`gcc`/`clang`, `-O2`/`-O0`, ASan+UBSan), upstream Frama-C `multidim` vs. control vs. thin-marshalled extracted `multidim-glue` Eva domain, direct calls on `MultidimGlue_core`, and replay of all 10 live reproducers.
- **Python test suite:** `tests/test_multidim_glue_verified.py` passing `pytest`, `ruff check`, `ruff format --check`, and `mypy`.
