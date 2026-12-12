# wp-region-why3-verified: `WpRegionWhy3_core` (Stage 39)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A unification-based points-to solver and checker over a statement language on numbered memory cells, where a solution maps each cell to a node and each node to one pointee node. Rocq definitions restate integer, address, memory-copy, byte-codec and set operations of the WP standard theory files, with addresses given as a base and an offset.
>
> **Central types:** `pexp` (inductive type, `5` constructors, [`WrwPointsTo.v`](./rocq/WrwPointsTo.v)); `stmt` (inductive type, `4` constructors, [`WrwPointsTo.v`](./rocq/WrwPointsTo.v)); `sol` (record, `2` fields, [`WrwPointsTo.v`](./rocq/WrwPointsTo.v)); `addr` (record, `2` fields, [`WrwWhy3Mem.v`](./rocq/WrwWhy3Mem.v)).
>
> **Limits of the model:**
>
> - Programs are lists of statements (assignment, store through a pointer, aggregate copy, byte-wise copy); branches, loops and calls are not statement constructors. (`stmt` in [`WrwPointsTo.v`](./rocq/WrwPointsTo.v))
> - A cell holds a pointer to a cell or an integer; offsets inside a cell and pointer arithmetic are not modelled. (`value` in [`WrwPointsTo.v`](./rocq/WrwPointsTo.v))
> - Region node construction and several alias operations are functions on an enumeration of input cases, not on program syntax. (`rinput` in [`WrwRegion.v`](./rocq/WrwRegion.v))
> - The theory files appear as Rocq definitions over unbounded integers and base-offset addresses. (`addr` in [`WrwWhy3Mem.v`](./rocq/WrwWhy3Mem.v))
>
> **Operations:** `37` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `18` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `1` class A1, `10` class B, `26` class C (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `3` of the operations that analyses call received the same arguments in every counted call. Analyses also call `2` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-12` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Rocq 9.2 + CompCert 3.18 (Track B) verification of three parts of Frama-C
35.0~~dev (Bromine, commit `438c6df4c2`):

- the WP Why3 standard theories
  `plugins/wp/share/why3/frama_c_wp/{cbits,cdiv,cint,cmath,memaddr,memory,membytes_le,membytes_be,sequence,vlist,vset}.mlw`;
- the Region analysis (`plugins/region/src`, `-region`,
  `-wp-model region`) and the WP memory models `MemRegion`,
  `RegionAnalysis`, `MemZeroAlias`, `MemVal` (`-wp-model eva`);
- the Alias analysis (`plugins/alias/src`, `-alias`).

The plan is [../docs/PLAN_WP_REGION_WHY3_VERIFIED.md](../docs/PLAN_WP_REGION_WHY3_VERIFIED.md);
the trusted base is [TCB_AUDIT.md](./TCB_AUDIT.md).

## Results

- Why3 theories: all 149 axioms of the 11 theories are proved in one
  standard model (no `False` derivable from them), mapped one by one in
  [rocq/axiom_coverage.json](./rocq/axiom_coverage.json), together with
  the `cdiv`, `memaddr`, `memory`, `vset`, and `sequence` lemmas. The
  shipped `membytes` `memcpy` definition is wrong (#282) and makes the
  admitted `*_copy_sep` lemmas false; two families of lemmas admitted by
  `MemBytes.ml` are inconsistent on the model (design findings).
- Region / WP memory models: soundness of unification-based region
  separation (`WrwPointsTo.exec_sound`, `separation_sound`,
  `WrwRegion.region_fixed_sound`), of `included` / `separated`
  (`WrwRegion.included_fixed_spec`), of callee contracts, and of all
  four `MemVal.ml` bugs (`separated` conjunction, inclusive range upper
  bound, hardcoded `initialized = p_true`, and `Base.Invalid -> {0}`);
  9 live defects.
- Alias: soundness of the may-alias relation
  (`WrwAlias.alias_fixed_sound`), byte-offset lvalue abstraction over
  C structs/unions (`WrwAlias.vertex_of_lval_fixed_spec`, sound and
  injective), summary global instantiation
  (`WrwAlias.inst_fixed_preserves_alias`), full-depth loop fixpoint
  inclusion (`WrwAlias.incl_fixed_spec`), and all three crash classes;
  6 live defects.
- CompCert 3.18 bridge: 21 theorems (`WrwCompCertBridge.v`) connecting
  32/64-bit `Int`/`Int64` arithmetic/shifts/bitwise, `Memdata` LE/BE
  codecs, arbitrary-`memory_chunk` `Mem.load_store_other`, `Mem.range_perm`,
  and `WrwPointsTo` / `WrwRegion` / `WrwAlias` (`mem_refines`).
- 147 theorems (43 lemmas, 190 total proved statements), 0 `Admitted`,
  0 custom axioms, 0 build warnings; 55 extracted operations (37
  verified, 18 `_upstream`).
- Differential suite: 5/5 parts, 16/16 live defects reproduced, 5/5
  Alias soundness defects reproduced in-process, 0 soundness
  disagreements, 14/14 mutants caught, 55/55 operations exercised.

## Rocq development

| File | Content |
|---|---|
| [rocq/WrwWhy3Int.v](./rocq/WrwWhy3Int.v) | cint, cdiv, every cbits axiom family for any width |
| [rocq/WrwWhy3Mem.v](./rocq/WrwWhy3Mem.v) | memaddr, memory, membytes codec and `memcpy` |
| [rocq/WrwWhy3Coll.v](./rocq/WrwWhy3Coll.v) | vlist, vset (all four range forms), sequence, cmath ExpLog |
| [rocq/WrwPointsTo.v](./rocq/WrwPointsTo.v) | points-to core (`SAssign`, `SStore`, `SCopy`, `SByteCopy`), soundness, validated solver |
| [rocq/WrwRegion.v](./rocq/WrwRegion.v) | region `included` / `separated`, constraint generator, contracts, all four `MemVal.ml` bugs, Region/ZeroAlias crash models |
| [rocq/WrwAlias.v](./rocq/WrwAlias.v) | may-alias, C struct/union byte-offset lvalue abstraction, global summary instantiation, loop inclusion, all three Alias crash models |
| [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v) | refutation / fixed pairs for all 16 live defects and sub-defects |
| [rocq/WrwApi.v](./rocq/WrwApi.v) | 55 extracted operations (37 verified, 18 `_upstream`) and API soundness theorems |
| [rocq/WrwCompCertBridge.v](./rocq/WrwCompCertBridge.v) | CompCert 3.18 bridge covering Why3 theories, `WrwPointsTo`, `WrwRegion`, and `WrwAlias` |
| [rocq/Extract.v](./rocq/Extract.v) | 147-theorem axiom audit and OCaml extraction |

## Confirmed defects

| Issue | Defect id | Class | Summary |
|---|---|---|---|
| #282 | `membytes_memcpy_length` | soundness | `memcpy` copies `size - offset` bytes; `assigns t[2..3]` havocs nothing under `-wp-model bytes` |
| #283 | `region_field_included` | soundness | write through `&s.a` separated from `s.a` (`included` depth pruning inverted) |
| #284 | `region_formals_separated` | soundness | `\separated(p,q)` proved for `f(&x,&x)` |
| #285 | `region_global_init` | soundness | `int *g = &x;` not linked to `x` |
| #286 | `region_uintptr_roundtrip` | soundness | pointer through `uintptr_t` gets a fresh region |
| #287 | `region_bytecopy_pointer` | soundness | byte-wise pointer copy keeps the old region (`annot.ml:107` skips arithmetic assigns) |
| #288 | `wp_from_nothing` | soundness | `assigns gp \from \nothing` lets WP prove `x == 1` after `*gp = 2` |
| #289 | `memval_may_must` | soundness | `-wp-model eva` (`MemVal.ml`): `separated` uses `&&` (`:637`) and inclusive `[a, a+n]` (`:621`), `initialized = p_true` (`:641`), `Base.Invalid -> {0}` (`:540`) |
| #290 | `region_crashes` | crash | integer-to-pointer store, flexible array member, incomplete array |
| #291 | `zeroalias_array_crash` | crash | `p[0]` under `-wp-model zeroalias` |
| #292 | `alias_crashes` | crash | mixed-arity indirect calls (`:821`), `fsucc_opt` on array-to-struct cast (`:46`), constant address (`:459`) |
| #293 | `alias_struct_copy` | soundness | `s2 = s1` dropped |
| #294 | `alias_union_fields` | soundness | union members are separate fields |
| #295 | `alias_global_summary` | soundness | `p = get()` returning `&g` not aliased with `&g` |
| #296 | `alias_loop_fixpoint` | soundness | depth-2 join in a loop lost |
| #297 | `alias_first_member_cast` | soundness | struct and first member through a cast split |

Reproducers and controls are in [diff/live/](./diff/live/).

## Running

Rocq gates (offline, no bind mounts):

```powershell
docker build -t wp-region-why3-rocq:local -f wp-region-why3-verified/docker/Dockerfile.rocq wp-region-why3-verified/docker
```

then copy the repository into a `--network=none` container
(`docker create` + `docker cp` + `docker start -a`) and run
`bash wp-region-why3-verified/rocq/verify.sh`; it writes
[rocq/rocq_report.json](./rocq/rocq_report.json). For proof iteration use
`.\tools\rocq_dev.ps1 check wp-region-why3 <File.v>`.

Differential suite: run `bash wp-region-why3-verified/diff/run_diff.sh`
the same way inside `framac-dropin-src:local`.

Host QA:

```powershell
python -m pytest wp-region-why3-verified/tests -n 0 -q
```

## Differential suite

[diff/run_diff.sh](./diff/run_diff.sh) runs offline in
`framac-dropin-src:local` and writes [diff/diff_report.json](./diff/diff_report.json)
(seed 42, 5/5 parts passed):

| Part | Content | Result |
|---|---|---|
| A | C99 oracle (truncated division, conversions, shifts, bit operations, little-endian codec, range overlap), gcc/clang x -O0/-O2 plus ASan+UBSan | 11,192 lines, byte-identical, sanitizers clean |
| B | live reproducers and controls ([diff/live/manifest.json](./diff/live/manifest.json)) with gcc / clang run-time witnesses | 16/16 defects reproduced, every control correct |
| C | 40 seeded pointer programs: gcc ASan+UBSan truth vs the extracted model vs live `-alias` | 400 pairs, 0 soundness disagreements; 82 live Alias misses (struct copy 20, `uintptr_t` round trip 59, both 3) |
| D | in-process probe loaded into Frama-C (`Alias.Analysis` / `Alias.API`) | 40 programs, 0 disagreements with the command line; 5/5 Alias soundness defects (#293, #294, #295, #296, #297) reproduced in-process |
| E | native harness over the extracted module: oracle replay, direct extracted defect witnesses, seeded sweeps, mutants | 79,226 checks, 16/16 direct extracted witnesses, 14/14 mutants caught, 55/55 operations exercised |

The `uintptr_t` misses of Part C are reported by Alias with an
`unsafe-cast` warning (see [TCB_AUDIT.md](./TCB_AUDIT.md)).

## Limits

See [TCB_AUDIT.md](./TCB_AUDIT.md), section 3: the region model abstracts
the sub-object graph and the unification, not the full cell layout;
crash defects are modeled as partial functions; Why3 lemmas without a
stored proof are modeled only where listed.
