# Verification Plan: `WpRegionWhy3_core` (`wp-region-why3-verified/`)

## 1. Objective

Stage 39 verifies three parts of Frama-C 35.0~~dev (Bromine, commit
`438c6df4c2`) in Rocq 9.2 against CompCert 3.18:

- The WP Why3 standard theories
  `plugins/wp/share/why3/frama_c_wp/{cbits,cdiv,cint,cmath,memaddr,memory,membytes_le,membytes_be,sequence,vlist,vset}.mlw`:
  every axiom is checked for consistency (a model satisfying all of
  them) and for agreement with C99 / CompCert.
- The Region analysis (`plugins/region/src`) and the WP memory models
  built on it or next to it (`MemRegion`, `RegionAnalysis`, `MemEmpty`,
  `MemZeroAlias`, `MemVal`, `Layout`, `Footprint`, `Matrix`): soundness
  of the union-find region abstraction and of region separation.
- The Alias analysis (`plugins/alias/src`): soundness of the may-alias
  relation.

Out of scope: `cfloat.mlw` and the Qed simplifiers (Stage 32, issues
#154-#179) and the WP VC calculus and tacticals (Stage 38, issues #219,
#221, #227-#235).

## 2. Module Decomposition

| File | Content |
|---|---|
| [`WrwWhy3Int.v`](../wp-region-why3-verified/rocq/WrwWhy3Int.v) | cint conversions (defining equations of the recursive `to_uintN` / `to_sintN`), cdiv lemmas, every cbits axiom family for an arbitrary width |
| [`WrwWhy3Mem.v`](../wp-region-why3-verified/rocq/WrwWhy3Mem.v) | memaddr predicates and lemmas, a model of the memaddr axioms, the Machine-model pigeonhole, memory `eqmem` / `memcpy` lemmas, the membytes codec and block `memcpy` (upstream and fixed) |
| [`WrwWhy3Coll.v`](../wp-region-why3-verified/rocq/WrwWhy3Coll.v) | vlist axioms, vset (all four range forms, `vsubset`, `vdisjoint`), sequence lemmas, cmath ExpLog (all 12 axioms, Stdlib.Reals) |
| [`WrwPointsTo.v`](../wp-region-why3-verified/rocq/WrwPointsTo.v) | unification points-to core: language (`SAssign`, `SStore`, `SCopy`, `SByteCopy`), concrete semantics, constraints, checker, soundness, validated union-find solver |
| [`WrwRegion.v`](../wp-region-why3-verified/rocq/WrwRegion.v) | region sub-object graph, `included` / `separated` (upstream and fixed), constraint generator (round trips, byte copies, initializers), `\from \nothing` contracts, all four `MemVal.ml` bugs, Region/ZeroAlias crash models |
| [`WrwAlias.v`](../wp-region-why3-verified/rocq/WrwAlias.v) | may-alias relation, upstream aggregate-copy handling, C struct/union byte-offset lvalue abstraction, global summary instantiation, loop fixpoint inclusion, all three Alias crash models |
| [`NegativeWitnesses.v`](../wp-region-why3-verified/rocq/NegativeWitnesses.v) | `refute_buggy_*` / `fixed_*_satisfies_spec` pairs for all 16 live defects and all sub-defects |
| [`WrwApi.v`](../wp-region-why3-verified/rocq/WrwApi.v) | 55 extracted operations (37 verified, 18 `_upstream`) and API soundness theorems |
| [`WrwCompCertBridge.v`](../wp-region-why3-verified/rocq/WrwCompCertBridge.v) | `Int`/`Int64` divs/mods/unsigned/signed/shifts/bitwise, `Memdata` LE/BE codecs, generalized `memory_chunk` `Mem.load_store_other`, `Mem.range_perm`, and `WrwPointsTo` / `WrwRegion` / `WrwAlias` `mem_refines` bridges |
| [`Extract.v`](../wp-region-why3-verified/rocq/Extract.v) | 147-theorem axiom audit and extraction |

## 3. Live Defects Refuted and Reproduced

| Issue | Defect id | Class | Component |
|---|---|---|---|
| #282 | `membytes_memcpy_length` | soundness | `membytes_{le,be}.mlw` `memcpy` passes an end index as a length |
| #283 | `region_field_included` | soundness | Region `included` prunes in the wrong depth direction |
| #284 | `region_formals_separated` | soundness | Region: formals get disjoint regions without a hypothesis |
| #285 | `region_global_init` | soundness | Region ignores global initializers |
| #286 | `region_uintptr_roundtrip` | soundness | Region: `uintptr_t` round trip gets a fresh region |
| #287 | `region_bytecopy_pointer` | soundness | Region: byte-wise pointer copies keep the old region (`annot.ml:107`) |
| #288 | `wp_from_nothing` | soundness | WP (Typed and region): `\from \nothing` pointer contract |
| #289 | `memval_may_must` | soundness | `MemVal` (`-wp-model eva`): `separated` uses `&&` (`:637`) and inclusive `[a, a+n]` (`:621`), `initialized = p_true` (`:641`), `Base.Invalid -> {0}` (`:540`) |
| #290 | `region_crashes` | crash | Region: integer-to-pointer store, flexible array member, incomplete array |
| #291 | `zeroalias_array_crash` | crash | `MemZeroAlias` on `p[0]` |
| #292 | `alias_crashes` | crash | Alias: mixed-arity indirect calls (`:821`), `fsucc_opt` array-to-struct cast (`:46`), constant address (`:459`) |
| #293 | `alias_struct_copy` | soundness | Alias drops aggregate assignments |
| #294 | `alias_union_fields` | soundness | Alias: union members are separate fields |
| #295 | `alias_global_summary` | soundness | Alias: global identity lost through a summary |
| #296 | `alias_loop_fixpoint` | soundness | Alias: shallow loop fixpoint test |
| #297 | `alias_first_member_cast` | soundness | Alias: struct vs first member through a cast |

Design findings (proved on the model, not reached by the provers live):
the `MemBytes.ml` float codec lemmas (`float_codec_lemmas`) and the
Machine-model `pointers_int_range` lemma against
`addr_of_int_bijection` (`addr_int_pigeonhole`). Rejected candidate:
`-wp-literals` string contents against signed `char` reads
(`literals_signed_char`). Candidates not reproduced live are listed in
[`diff/live/manifest.json`](../wp-region-why3-verified/diff/live/manifest.json).

## 4. Verification Gates

[`rocq/verify.sh`](../wp-region-why3-verified/rocq/verify.sh), offline
in `wp-region-why3-rocq:local`, writes `rocq_report.json`:

1. Source hygiene: no `Admitted` / `admit` / `Axiom` / `Parameter` /
   top-level `Variable`, ASCII, LF, at most 1,500 lines per file, no
   solver cache, shim byte-identical to `fval-verified`.
2. Clean dune build (`-j 4`), 0 build warnings.
3. `Print Assumptions` for every `Theorem` and `Corollary`, three-class
   audit.
4. Fresh extraction byte-identical to `rocq/extracted/`, no `Obj.magic`,
   `assert false`, `==`, mutable state.
5. OCaml compile, interface check (55 operations), smoke tests of every
   defect pair and sub-defect.
6. Negative-witness catalogue checked strictly against
   `diff/diff_report.json` (fails if any `class=bug` witness is
   unconfirmed).

[`diff/run_diff.sh`](../wp-region-why3-verified/diff/run_diff.sh), offline
in `framac-dropin-src:local`, writes `diff_report.json` (Parts A-E: C99
oracle, live reproducers and controls, seeded programs, in-process
probe, extracted harness with 14 mutants).

## 5. Shipped Results and Plan Deviations

- 149 / 149 Why3 axioms proved in one model
  ([`rocq/axiom_coverage.json`](../wp-region-why3-verified/rocq/axiom_coverage.json)).
- 16 live defects filed (#282-#297), each with a reproducer, a control,
  a Rocq refutation / fixed-specification pair, and direct extracted
  verified vs `_upstream` operations.
- Deviation: the region model abstracts the sub-object graph and the
  points-to unification, not the full `Compound` / gcd cell layout of
  `region/src/memory.ml`; `Layout.ml` (WP) is dead code re-exported by
  `wp.ml` only, and `Footprint.ml` / `Matrix.ml` showed no defect.
- Deviation: crash defects are modeled as partial functions on the
  reproducer inputs.
