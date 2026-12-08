# wp-region-why3-verified: `WpRegionWhy3_core` (Stage 39)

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
  [rocq/axiom_coverage.json](./rocq/axiom_coverage.json). The shipped
  `membytes` `memcpy` definition is wrong (#282) and makes the admitted
  `*_copy_sep` lemmas false; two families of lemmas admitted by
  `MemBytes.ml` are inconsistent on the model (design findings).
- Region / WP memory models: soundness of unification-based region
  separation (`WrwPointsTo.exec_sound`, `separation_sound`,
  `WrwRegion.region_fixed_sound`) and of `included` / `separated`
  (`WrwRegion.included_fixed_spec`); 9 live defects.
- Alias: soundness of the may-alias relation
  (`WrwAlias.alias_fixed_sound`); 6 live defects.
- 101 theorems, 0 `Admitted`, 0 custom axioms; 36 extracted operations.
- Differential suite: 5/5 parts, 16/16 live defects reproduced, 0
  soundness disagreements, 9/9 mutants caught, 36/36 operations exercised.

## Rocq development

| File | Content |
|---|---|
| [rocq/WrwWhy3Int.v](./rocq/WrwWhy3Int.v) | cint, cdiv, every cbits axiom family for any width |
| [rocq/WrwWhy3Mem.v](./rocq/WrwWhy3Mem.v) | memaddr, memory, membytes codec and `memcpy` |
| [rocq/WrwWhy3Coll.v](./rocq/WrwWhy3Coll.v) | vlist, vset, cmath ExpLog |
| [rocq/WrwPointsTo.v](./rocq/WrwPointsTo.v) | points-to core, soundness, validated solver |
| [rocq/WrwRegion.v](./rocq/WrwRegion.v) | region `included` / `separated`, constraint generator |
| [rocq/WrwAlias.v](./rocq/WrwAlias.v) | may-alias relation |
| [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v) | refutation / fixed pairs |
| [rocq/WrwApi.v](./rocq/WrwApi.v) | extracted interface |
| [rocq/WrwCompCertBridge.v](./rocq/WrwCompCertBridge.v) | CompCert 3.18 bridge |
| [rocq/Extract.v](./rocq/Extract.v) | axiom audit, extraction |

## Confirmed defects

| Issue | Defect id | Class | Summary |
|---|---|---|---|
| #282 | `membytes_memcpy_length` | soundness | `memcpy` copies `size - offset` bytes; `assigns t[2..3]` havocs nothing under `-wp-model bytes` |
| #283 | `region_field_included` | soundness | write through `&s.a` separated from `s.a` (`included` depth pruning inverted) |
| #284 | `region_formals_separated` | soundness | `\separated(p,q)` proved for `f(&x,&x)` |
| #285 | `region_global_init` | soundness | `int *g = &x;` not linked to `x` |
| #286 | `region_uintptr_roundtrip` | soundness | pointer through `uintptr_t` gets a fresh region |
| #287 | `region_bytecopy_pointer` | soundness | byte-wise pointer copy keeps the old region |
| #288 | `wp_from_nothing` | soundness | `assigns gp \from \nothing` lets WP prove `x == 1` after `*gp = 2` |
| #289 | `memval_may_must` | soundness | `-wp-model eva` proves `!\separated`, `\initialized`, `\valid_read` from may-facts |
| #290 | `region_crashes` | crash | integer-to-pointer store, flexible array member, incomplete array |
| #291 | `zeroalias_array_crash` | crash | `p[0]` under `-wp-model zeroalias` |
| #292 | `alias_crashes` | crash | mixed-arity indirect call, array cast, constant address |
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
| C | 40 seeded pointer programs: gcc ASan+UBSan truth vs the extracted model vs live `-alias` | 400 pairs, 0 soundness disagreements; 78 live Alias misses (struct copy 23, `uintptr_t` round trip 52, both 3) |
| D | in-process probe loaded into Frama-C (`Alias.Analysis` / `Alias.API`) | 40 programs, 0 disagreements with the command line; #293, #294, #295, #297 reproduced in-process |
| E | native harness over the extracted module: oracle replay, defect witnesses, seeded sweeps, mutants | 67,446 checks, 16/16 witnesses, 9/9 mutants caught, 36/36 operations exercised |

The `uintptr_t` misses of Part C are reported by Alias with an
`unsafe-cast` warning (see [TCB_AUDIT.md](./TCB_AUDIT.md)).

## Limits

See [TCB_AUDIT.md](./TCB_AUDIT.md), section 3: the region model abstracts
the sub-object graph and the unification, not the full cell layout;
crash defects are modeled as partial functions; Why3 lemmas without a
stored proof are modeled only where listed.
