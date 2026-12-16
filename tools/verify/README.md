# Shared Offline Rocq 9.2 Verification Runner (`tools/verify/`)

`tools/verify/` replaces the duplicated per-stage `*/rocq/verify.sh` scripts with a single
Python 3 stdlib-only runner driven by a declarative `<stage>/rocq/stage.toml` configuration.

## Architecture

- [`./run_verify.py`](./run_verify.py): CLI entry point (`python3 tools/verify/run_verify.py --config <stage>/rocq/stage.toml`).
  Executes all 6 verification gates in sequence, cleans up temporary directories, writes
  `rocq_report.json` on success, and writes the failure-mode `rocq_report.json` on failure.
- [`./config.py`](./config.py): TOML loader (`tomllib`, Python 3.11+ stdlib) and typed configuration dataclasses.
- [`./coq_parse.py`](./coq_parse.py): string-literal-aware Coq/Rocq comment stripper, declaration parsers,
  extraction directive/root parsers, and alpha-equivalence checker for `ExtractDiff.v` parity.
- [`./hygiene.py`](./hygiene.py): Gate 1 (`source_hygiene`) -- exact `.v` list, forbidden proof holes/axioms,
  balanced `Section ... End` tracking, ASCII/LF/TAB/line-limit checks, solver caches, stray build outputs,
  and shim purity/parity against `fval-verified/rocq`.
- [`./build.py`](./build.py): Gate 2 (`clean_build`) -- stages `dune-project`, `dune`, `.v` files, and transitive
  sibling theories into an isolated temp workspace, runs bounded offline `dune build`, verifies zero solver
  caches, and counts stage warnings.
- [`./assumptions.py`](./assumptions.py): Gate 3 (`assumption_audit`) -- strict `Print Assumptions` audit against
  `Extract.v`, three-class classification (`closed`, `reals`, `reals_compcert`), per-file max class checks,
  and theorem/lemma/LoC census.
- [`./extraction.py`](./extraction.py): Gate 4 (`extraction_hygiene`) -- fresh-vs-committed parity, zero
  `Obj.magic` / `assert false` / `==` / mutable refs / `Rdefinitions` / `Classical` / `Float.`, and
  optional `Extract.v` vs `ExtractDiff.v` parity.
- [`./ocaml_check.py`](./ocaml_check.py): Gate 5 (`ocaml_compile_and_smoke`) -- native OCaml compilation
  against Zarith/float shims, signature drift checks, and runtime smoke tests.
- [`./witnesses.py`](./witnesses.py) and [`./report.py`](./report.py): Gate 6 (`negative_witnesses_and_report`) --
  `NegativeWitnesses.v` catalogue verification, `../diff/diff_report.json` cross-checks, bridge/composition
  metadata, and exact key-ordered `rocq_report.json` emission.
- [`./verify_shim.sh`](./verify_shim.sh): 6-line shell template that per-stage `*/rocq/verify.sh` scripts will
  adopt once `align/phase-6` merges.
- [`./audit_configs.py`](./audit_configs.py): static auditor checking all 50 `stage.toml` files against
  `ledger/stages.toml`, on-disk `.v` files, `dune`, `extracted/`, `rocq_report.json`, and legacy `verify.sh`.
- [`./check_equivalence.py`](./check_equivalence.py): offline Docker (`--network=none`, `docker cp`) equivalence
  harness comparing legacy `verify.sh` against `run_verify.py --config stage.toml`.

## Volatile Fields

When comparing `rocq_report.json` produced by legacy `verify.sh` and `tools/verify/run_verify.py` in the
same offline container, only wall-clock build duration is volatile:

- `build_time_seconds` (flat schemas, 48 stages)
- `build_seconds` (nested schemas, 2 stages: `apron-glue-verified`, `multidim-glue-verified`)

Every other key (order, type, and value) and every extracted `.ml`/`.mli` file must match identically.

## Standalone Scripts (Intentionally Not Folded)

55 `verify.sh` scripts exist across the repository. 50 of them (49 registered `*-verified` stages plus
`cil-clight-bridge`) share the 6-gate Rocq extraction pipeline and have a `<stage>/rocq/stage.toml`.
The remaining 5 scripts are intentionally kept standalone:

1. `hptmap-verified/verify.sh` (registered stage 47): host-side two-container orchestrator driving both
   `hptmap-rocq:local` (with `diff/hc_hptmap.{ml,mli}`) and `framac-dropin-src:local` (differential harness
   and scaling microbenchmark), writing `diff/rocq_report.json`, `diff/diff_report.json`, and
   `diff/bench_report.json`. Has no `hptmap-verified/rocq/verify.sh`.
2. `ival-verified/cameleer/verify.sh`: 5-line Track A Why3/Cameleer shim calling
   `ival-verified/cameleer/run_verify.py`.
3. `wp-why3-proofcheck/rocq/verify.sh`: wrapper invoking two Why3 realization sub-harnesses
   (`realizations_int_mem/verify_int_mem.sh` and `realizations_float_math/verify_float_math.sh`) and
   merging their sub-reports into a Why3-obligation report.
4. `aes128-case-study/rocq/verify.sh`: standalone 3-step proof-only case study (no extraction or shims;
   runs `Audit.v` via `rocq compile` and writes `../reports/rocq_report.json`).
5. `p384-case-study/rocq/verify.sh`: standalone 3-step proof-only case study (no extraction or shims;
   runs `Audit.v` via `rocq compile` and writes `../reports/rocq_report.json`).
