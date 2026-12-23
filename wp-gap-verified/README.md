# wp-gap-verified: `WpGap_core` (Stage 49)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** First-order sequents over unbounded integers with arrays, records and sequences, where hypotheses are nested steps and tactics map a sequent to an optional list of sequents; and predicates with explicit store, havoc and snapshot operations over a heap of indexed chunks, lowered to first-order formulas over chunk variables. Further models cover a control-flow graph of assign, assert, goto, branch and return instructions, memory-partition records and region layout types, and encoding and decoding of bounded integers.
>
> **Central types:** `iterm` (inductive type, `13` constructors, [`WgSequent.v`](./rocq/WgSequent.v)); `wform` (inductive type, `20` constructors, [`WgSequent.v`](./rocq/WgSequent.v)); `wstep` (inductive type, `3` constructors, [`WgSequent.v`](./rocq/WgSequent.v)); `vc_pred` (inductive type, `10` constructors, [`WgSigmaLowering.v`](./rocq/WgSigmaLowering.v)).
>
> **Limits of the model:**
>
> - Integer terms have addition, subtraction, bitwise and shift operators, array and record reads and function application; there is no multiplication, division, real or floating-point term form. (`iterm` in [`WgSequent.v`](./rocq/WgSequent.v))
> - The heap is a function from a chunk identifier to a function from an integer index to an integer. (`heap_state` in [`WgSigmaLowering.v`](./rocq/WgSigmaLowering.v))
> - Terms of the store-and-havoc predicates have constant, chunk read, labelled chunk read, addition, subtraction and multiplication forms. (`vc_term` in [`WgSigmaLowering.v`](./rocq/WgSigmaLowering.v))
> - Control-flow instructions are assign, assert, goto, branch and return over expressions with variable, constant, addition and subtraction forms. (`cinstr` in [`WgCfgFrontier.v`](./rocq/WgCfgFrontier.v))
>
> **Operations:** `44` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `18` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `12` class A1, `3` class B, `28` class C; `1` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `1` of the operations that analyses call received the same arguments in every counted call. Analyses also call `9` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-19`. The differential script passed on `2026-12-19` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Rocq 9.2 + CompCert 3.18 (Track B) verification closing the remaining
formal verification gaps across Frama-C 35.0~~dev (Bromine, commit
`438c6df4c2`) WP (`plugins/wp/src/`, `plugins/wp/share/why3/frama_c_wp/`),
Region (`plugins/region/src/`), and Qed (`src/lib/qed/`):

- **Area 1:** remaining unproved `cmath.mlw` and `membytes_{le,be}.mlw`
  lemmas, `MemBytes.ml` `Admit` lemma families, and `#288` (`\from \nothing`)
  default `Typed` root-cause isolation (`RefUsage` + `MemVar` +
  `AssignsCompleteness` + `MemoryContext`).
- **Area 2:** `Sigma` heap-chunk VC-to-sequent lowering plus soundness
  models for `Cvalues`, `LogicSemantics`, `wpRTE`, `RefUsage`,
  `Why3Import`, `driver`, `Vset`, `Vlist`, `Matrix`, `Definitions`,
  `AssignsCompleteness`, and `wpReached`.
- **Area 3:** infinite-carrier (`Z`) FO sequents, all 11 remaining WP
  tacticals (`TacArray`, `TacBitrange`, `TacBitwised`, `TacChoice`,
  `TacCompound`, `TacFilter`, `TacInstance`, `TacNormalForm`, `TacRange`,
  `TacSequence`, `TacUnfold`), and `ProofScript` replay soundness.
- **Area 4:** `Caveat` memory hypotheses (`MemoryContext.main_separation`
  with `nullable_args`), dynamic `malloc`/`free` liveness, full `Region`
  `Compound` range / gcd cell / access-flag layout, unstructured `goto`
  variant-based termination, and `__attribute__((constructor))` control-flow
  initializer retention.

The verification plan is
[../docs/PLAN_WP_GAP_VERIFIED.md](../docs/PLAN_WP_GAP_VERIFIED.md);
the trusted computing base audit is [TCB_AUDIT.md](./TCB_AUDIT.md).

## Results

- **Rocq development:** 14 `.v` files, 9,460 LoC, 172 audited theorems
  (158 lemmas, 330 total proved statements; 159 `Closed under the global
  context`, 13 `Stdlib.Reals`-only across `WgWhy3Math.v` and
  `WpGapCompCertBridge.v`, 0 CompCert `Events` parameters, 0 custom
  axioms), 0 `Admitted`, 0 build warnings; 48 extracted `api_*`
  operations (33 verified, 15 `_upstream`).
- **CompCert 3.18 bridge:** 18 theorems in
  [rocq/WpGapCompCertBridge.v](./rocq/WpGapCompCertBridge.v) directly
  importing `compcert.lib.{Integers,Coqlib}` and
  `compcert.common.{AST,Values,Memdata,Memory}` (byte codecs, `Sigma`
  chunk `Mem.load_store_other`, `Mem.weak_valid_pointer`, `TacBitrange` /
  `TacBitwised` 32/64-bit bounds, `Caveat` separation, `Mem.alloc` /
  `Mem.free` liveness, and `align_chunk` gcd divisibility).
- **Confirmed live defects:** 8 newly filed issues (`#422`-`#429`,
  including 5 soundness defects, 2 crash/abort defects, and 1 functional
  bug) plus `#288` (`wp_from_nothing`) Typed root-cause reproducer, all
  9/9 reproduced live with paired controls and C99 ASan+UBSan ground
  truth, plus 6 model-only design/candidate audits.
- **Differential suite:** 5/5 parts passed offline (`--network=none`) in
  `framac-dropin-src:local` (seed 42): 2,088-line 4-way C99 oracle (0
  disagreements), 9/9 live defects + controls + exec witnesses, 40/40
  seeded C99+ACSL programs (0 soundness disagreements), 10/10 in-process
  WP/Region/Qed OCaml API checks, 15,200 extracted sweep checks, 15/15
  mutants caught, 48/48 API operations exercised.

## Rocq development

| File | Content |
|---|---|
| [rocq/WgWhy3Math.v](./rocq/WgWhy3Math.v) | Remaining unproved `cmath.mlw` lemmas and domain-guard audits |
| [rocq/WgWhy3MemBytes.v](./rocq/WgWhy3MemBytes.v) | Remaining `membytes_{le,be}.mlw` lemmas, `MemBytes.ml` `Admit` audits, `#288` Typed & `#427` `RefUsage` models |
| [rocq/WgSigmaLowering.v](./rocq/WgSigmaLowering.v) | `Sigma` chunk allocation/writes/assigned/merge and VC-to-sequent lowering soundness |
| [rocq/WgCompilerLogic.v](./rocq/WgCompilerLogic.v) | `Cvalues.subset` (`#423`), `LogicSemantics.Ppointer_comparable` (`#424`), `wpRTE` (`#426`), `Vset`, `Vlist`, `Matrix`, `AssignsCompleteness`, `wpReached` |
| [rocq/WgWhy3Import.v](./rocq/WgWhy3Import.v) | `Definitions`, `Why3Import.lt_of_ts` recursive `Ddata` (`#428`), `driver.ml` `BOOLEAN` kind (`#429`) |
| [rocq/WgSequent.v](./rocq/WgSequent.v) | Infinite-carrier (`Z`) FO sequents, substitution, and subterm rewriting |
| [rocq/WgTacticalsA.v](./rocq/WgTacticalsA.v) | `TacArray`, `TacChoice`, `TacCompound`, `TacFilter`, `TacInstance`, `TacUnfold` |
| [rocq/WgTacticalsB.v](./rocq/WgTacticalsB.v) | `TacBitrange` (`#425`), `TacBitwised`, `TacNormalForm`, `TacRange`, `TacSequence`, `ProofScript` replay soundness |
| [rocq/WgMemFrontier.v](./rocq/WgMemFrontier.v) | `Caveat` `nullable_args` separation (`#422`), dynamic `malloc`/`free` liveness, `Region` `Compound` range/gcd/access layout |
| [rocq/WgCfgFrontier.v](./rocq/WgCfgFrontier.v) | Unstructured `goto`-cycle variant termination, `wpReached`, `__attribute__((constructor))` control-flow retention |
| [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v) | `refute_buggy_*` / `fixed_*_satisfies_spec` pairs for all 9 live defects and 6 design/candidate findings |
| [rocq/WpGapApi.v](./rocq/WpGapApi.v) | 48 extracted operations (33 verified, 15 `_upstream`) and closed API soundness theorems |
| [rocq/WpGapCompCertBridge.v](./rocq/WpGapCompCertBridge.v) | Direct upstream `coq-compcert.3.18` bridge (18 theorems across Areas 1-4) |
| [rocq/Extract.v](./rocq/Extract.v) | 172-theorem `Print Assumptions` audit and clean OCaml extraction |

## Confirmed live defects

| Issue | Defect id | Area | Class | Summary |
|---|---|---|---|---|
| #422 | `caveat_nullable_missing_sep` | Area 4 | soundness | `MemoryContext.main_separation` omits non-nullable separation when `nullable_args` is non-empty; `Caveat -wp-check-memory-model` proves aliasing call and false postcondition |
| #423 | `wp_subset_union` | Area 2 | soundness | `Cvalues.subset` encodes pointer-set union inclusion as exists-branch inclusion; WP proves `ensures \false` Valid by Qed from `\subset(&a[0..1], \union(&a[0], &a[1]))` |
| #424 | `wp_pointer_comparable` | Area 2 | soundness | `LogicSemantics.Ppointer_comparable` checks only `base(a)==base(b)`; WP proves `\false` from valid `(&x, NULL)` and proves OOB `(&a[0]+10, &a[0])` Valid |
| #425 | `tac_bitrange_land_any` | Area 3 | soundness | `TacBitrange.land_leq ~positive:false` uses `F.p_any` instead of `F.p_all`; `Wp.bitrange` proves `(-1 & 1) <= 0` and `(-6 & 0) <= -5` Valid |
| #426 | `wprte_special_float_status` | Area 2 | soundness | `wpRTE.ml:97` checks `Float_to_int.is_computed` for `"special float"`, silently skipping `\is_finite` RTE guards and `Missing RTE guards` warnings |
| #427 | `refusage_param_byaddr` | Area 2 | crash/abort | `RefUsage.param ByAddr` returns `E.bot`, dropping caller `&x` when callee spec mentions `&p` and aborting WP with `Address of logic value` |
| #428 | `why3import_recursive_ddata` | Area 2 | crash/abort | `Why3Import.lt_of_ts` inserts into `env.tenv` after `cli_of_constr`, duplicating recursive `Ddata` types and aborting Frama-C |
| #429 | `driver_boolean_kind` | Area 2 | bug | `driver.ml:61` maps `BOOLEAN -> A` instead of `B`, breaking external driver lookup for boolean-typed logic functions |
| #288 | `wp_from_nothing_typed` | Area 1/2 | soundness | Default `Typed` (`RefUsage` + `MemVar`) keeps `x` in scalar chunk `SVAR x` across `assigns gp \from \nothing`, proving `x == 1` Valid (`Typed+raw` control leaves it unproved) |

Reproducers and controls are in [diff/live/](./diff/live/) and indexed in
[diff/live/manifest.json](./diff/live/manifest.json).

## Differential suite

[diff/run_diff.sh](./diff/run_diff.sh) runs offline (`--network=none`) in
`framac-dropin-src:local` and writes
[diff/diff_report.json](./diff/diff_report.json) (seed 42, 5/5 parts passed):

| Part | Content | Result |
|---|---|---|
| A | C99 oracle ([diff/c99_wg_oracle.c](./diff/c99_wg_oracle.c)) across Areas 1-4, gcc/clang x `-O0`/`-O2` plus ASan+UBSan | 2,088 lines, byte-identical, sanitizers clean |
| B | Live vanilla Frama-C reproducers and paired controls ([diff/live/manifest.json](./diff/live/manifest.json)) with gcc/clang runtime witnesses | 9/9 live defects reproduced, all controls and exec witnesses passed |
| C | 40 seeded C99+ACSL programs ([diff/seeded_programs.py](./diff/seeded_programs.py)): gcc ASan+UBSan ground truth vs extracted model vs live WP | 40/40 sanitizers clean, 40/40 model ok, 0 soundness disagreements, 40/40 live WP ran |
| D | In-process OCaml probe ([diff/diff_probe_upstream.ml](./diff/diff_probe_upstream.ml)) exercising `Wp`/`Region`/`Qed` APIs directly | 10/10 checks passed (`TacBitrange`, `Vset`, `WpReached`, `Sigma`, `Cint`, 13 tacticals, `Region.Ranges`) |
| E | Native harness over extracted `Wp_gap_core_rocq` ([diff/diff_probe_extracted.ml](./diff/diff_probe_extracted.ml)) | 2,088/2,088 oracle lines (0 disagreements), 9/9 direct witnesses, 15,200 sweep checks, 15/15 mutants caught, 48/48 API ops exercised |

## Running

Build the Track B Rocq image:

```powershell
docker build -t wp-gap-rocq:local -f wp-gap-verified/docker/Dockerfile.rocq wp-gap-verified/docker
```

Run the 6-gate offline Rocq verification inside a `--network=none`
container (`docker create` + `docker cp` + `docker start -a`):
`bash wp-gap-verified/rocq/verify.sh` writes
[rocq/rocq_report.json](./rocq/rocq_report.json).

Run the 5-part offline differential suite the same way inside
`framac-dropin-src:local`: `bash wp-gap-verified/diff/run_diff.sh` writes
[diff/diff_report.json](./diff/diff_report.json).

Host QA:

```powershell
python -m pytest wp-gap-verified/tests -n 0 -q
```
