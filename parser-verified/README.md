# parser-verified: `Parser_core` (Stage 45)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A parser from a list of expression tokens to a C expression tree with integer constants, variables, unary, binary and conditional operators, and a parser from annotation tokens to an annotation expression tree that adds relations, sizeof, quantifiers and let. Around them are byte-string functions for integer literals, comment and annotation boundaries, line directives and escape decoding, a scoped typedef and identifier environment, a parameter-declaration disambiguation rule, and models of annotation attachment and classification.
>
> **Central types:** `c_tok` (inductive type, `27` constructors, [`ParserTypes.v`](./rocq/ParserTypes.v)); `c_expr` (inductive type, `5` constructors, [`ParserTypes.v`](./rocq/ParserTypes.v)); `acsl_tok` (inductive type, `39` constructors, [`ParserTypes.v`](./rocq/ParserTypes.v)); `acsl_expr` (inductive type, `10` constructors, [`ParserTypes.v`](./rocq/ParserTypes.v)).
>
> **Limits of the model:**
>
> - The C token type has integer, identifier, named-type, parenthesis and operator tokens; it has no keyword, brace, semicolon or string-literal token. (`c_tok` in [`ParserTypes.v`](./rocq/ParserTypes.v))
> - The C syntax tree has expressions only: constant, variable, unary, binary and conditional. (`c_expr` in [`ParserTypes.v`](./rocq/ParserTypes.v))
> - No function maps a byte string to a list of C tokens; the C expression parser takes a token list as input. (`api_parse_c_expr` in [`ParserApi.v`](./rocq/ParserApi.v))
> - The statement type is a skeleton with assignment, label, ghost sequence, block and contract forms, in which an assignment carries only an integer identifier. (`c_stmt_item` in [`CParserCore.v`](./rocq/CParserCore.v))
>
> **Operations:** `56` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `37` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `6` class A1, `26` class B, `23` class C; `1` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `4` of the operations that analyses call received the same arguments in every counted call. Analyses also call `3` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-12` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

This stage formally models, and proves in Rocq 9.2 against CompCert 3.18 and
Flocq 4.2.2, the C and ACSL lexer/parser front end of Frama-C 35.0~~dev
(Bromine, commit `438c6df4c2`, Docker image `framac-dropin-src:local`), closing
the Frama-C kernel front end to 100%:

- `src/kernel/internals/parsing/clexer.mll` (903 LoC) + `clexer.mli` (46 LoC)
- `src/kernel/internals/parsing/cparser.mly` (1,908 LoC)
- `src/kernel/internals/parsing/logic_preprocess.mll` (533 LoC) + `logic_preprocess.mli` (25 LoC)
- `src/kernel/internals/parsing/logic_lexer.mll` (673 LoC) + `logic_lexer.mli` (38 LoC)
- `src/kernel/internals/parsing/logic_parser.mly` (2,310 LoC)
- `src/kernel/internals/parsing/errorloc.ml` (424 LoC) + `errorloc.mli` (93 LoC)
- `src/kernel/internals/parsing/lexerhack.ml` (35 LoC) + `lexerhack.mli` (23 LoC)
- `src/kernel/internals/parsing/parse_env.ml` (96 LoC) + `parse_env.mli` (13 LoC)

Total target surface: 6,882 LoC.

The extracted OCaml model runs side by side with the live Frama-C kernel and
C99 compilers (`gcc` 14.2.0 / `clang` 19.1.7) in a five-part offline
differential suite.

## Results

- **Proofs:** 213 Theorems and 53 Lemmas (266 proved statements across 11 Rocq
  files, 7,628 LoC), with 0 `Admitted` and 0 custom axioms. 206 theorems are
  closed under the global context; 7 theorems in
  [ParserCompCertBridge.v](./rocq/ParserCompCertBridge.v) depend only on
  `Stdlib.Reals` axioms imported via CompCert `Float.from_parsed`, Flocq `B2R`,
  and `Cop.sem_*`; 0 theorems depend on CompCert `Events` parameters (see
  [TCB_AUDIT.md](./TCB_AUDIT.md)).
- **Extraction:** 93 exported `api_*` operations (56 verified + 37 `_upstream`
  faithful models of defective upstream functions), extracted cleanly with 0
  `Obj.magic`, 0 `assert false`, 0 `==`, 0 mutable refs, 0 `Rdefinitions`, and
  0 `Classical`, using [zarith_shim.ml](./rocq/zarith_shim.ml) byte-identical
  to [../fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml).
- **Defects:** 11 confirmed live defect groups, all filed on GitHub
  (#331-#341), including 10 soundness-impacting defect groups (comment-to-code
  injection in default `-pp-annot`, silent code/spec deletion on `/*@*/` and
  `#line` trailing backslash, ISO C99 6.7.5.3p11 `int (T)` parameter misparse,
  silent contract and `loop assigns` drops, `\x` hex-escape byte splitting,
  `check requires` variable consumption, and unary `+` erasure breaking
  `sizeof(+c)`).
- **Differential suite:** 5 / 5 parts passed:
  - Part A: 95-line C99 parser oracle (`c99_parser_oracle.c`) 4-way
    byte-identical (`gcc`/`clang` x `-O0`/`-O2`, `-std=c99 -Wall -Wextra -Werror`)
    and GCC ASan+UBSan clean.
  - Part B: 11 / 11 live defects reproduced with paired controls and C99
    execution witnesses.
  - Part C: 40 seeded C99 + ACSL programs (seed 42): 40 / 40 model equals C
    ground truth, 40 / 40 sanitizers clean, 40 / 40 live verdicts match the
    `_upstream` model, 10 soundness disagreements 100% attributed (5
    `bug_logic_lexer_hex_oct_ucn`, 5 `bug_logic_parser_unary_plus`), 0
    unexplained disagreements.
  - Part D: 92 in-process live Frama-C kernel calls across 15 families
    (`Clexer`, `Lexerhack`, `Frontc`/`Cparser`, `Logic_preprocess`,
    `Logic_lexer`, `Logic_parser`), 92 / 92 live equals `_upstream`, verified
    diverges strictly on defects, 11 / 11 defects reproduced in-process.
  - Part E: 95 / 95 oracle lines replayed (0 disagreements), 11 / 11 defect
    witnesses passed, 19,100 property sweep checks (0 refutations of verified
    operations), 12 / 12 mutants caught, 93 / 93 exported `api_*` operations
    covered.

## Rocq Development

| File | Upstream Counterpart | Theorems | Lemmas | LoC |
| --- | --- | ---: | ---: | ---: |
| [ParserTypes.v](./rocq/ParserTypes.v) | Shared byte strings, positions, C/ACSL tokens & ASTs | 1 | 6 | 434 |
| [CLexerCore.v](./rocq/CLexerCore.v) | `clexer.mll`, `errorloc.ml` | 13 | 9 | 904 |
| [LexerhackEnv.v](./rocq/LexerhackEnv.v) | `lexerhack.ml`, `clexer.mll`, `parse_env.ml` | 6 | 2 | 407 |
| [CParserCore.v](./rocq/CParserCore.v) | `cparser.mly` | 11 | 0 | 401 |
| [LogicPreprocess.v](./rocq/LogicPreprocess.v) | `logic_preprocess.mll` (`-pp-annot`) | 16 | 14 | 881 |
| [LogicLexerCore.v](./rocq/LogicLexerCore.v) | `logic_lexer.mll` | 22 | 2 | 665 |
| [LogicParserCore.v](./rocq/LogicParserCore.v) | `logic_parser.mly` | 35 | 13 | 1,493 |
| [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) | Refutation/fix proofs for all 11 defects (#331-#341) | 68 | 0 | 777 |
| [ParserApi.v](./rocq/ParserApi.v) | Unified 93-operation extracted API | 12 | 0 | 473 |
| [ParserCompCertBridge.v](./rocq/ParserCompCertBridge.v) | CompCert 3.18 (`Integers`, `Floats`, `Ctypes`, `Cop`) & Flocq 4.2.2 | 29 | 7 | 709 |
| [Extract.v](./rocq/Extract.v) | 213 `Print Assumptions` directives + OCaml extraction | 0 | 0 | 484 |
| **Total** | **All 8 upstream parser modules (6,882 LoC)** | **213** | **53** | **7,628** |

## Confirmed Live Defects

| Defect ID | Issue | Failure Class | Upstream File(s) | Summary |
| --- | --- | --- | --- | --- |
| `bug_clexer_comment_eat` | #331 | Soundness + Crash | `clexer.mll:338-340,391-405,483-487,775-781,817,891-894` | `/*@*/` silently deletes subsequent C code and ACSL until next `*/`; `#line "foo\\"` swallows code across lines; `//@ ghost ... //@` leaks ghost mode; `/*@ ghostelse */` crashes. |
| `bug_clexer_wide_hex_escape` | #332 | Soundness | `clexer.mll:285-294,461,544-566,797-814`, `cparser.mly:185-190` | UTF-8 wide literals decoded byte-by-byte; uppercase `\X` mislexed as hex escape; 64-bit hex wraparound bypasses range check. |
| `bug_cparser_param_typedef` | #333 | Soundness | `cparser.mly:1363-1386,1409-1421,1486-1507` | ISO C99/C11 6.7.5.3p11 violation: `int (T)` silently misparsed as named parameter `int T` instead of function pointer `int (*)(T)` (WP proves false `_Generic` branch Valid). |
| `bug_cparser_spec_drop_misattach` | #334 | Soundness | `cparser.mly:110-115,900-953,980-994,1069-1078` | `SPEC` silently dropped on `typedef`/`ONLYTYPEDEF`; statement contract before multi-statement ghost block narrows to first stmt; `SPEC` before `L:` marks false contract Dead. |
| `bug_lexerhack_context_desync` | #335 | Valid-Rejected + Precision | `clexer.mll:217-250`, `cparser.mly:1064,1135`, `parse_env.ml:54-69` | `add_type` not recorded in undo stack; single-bool `typedef_decl` clobbered; `for`-init and `ghost_parameter` scope leaks; `Parse_env` skips flagless/multi-flag/CRLF `#line` directives. |
| `bug_logic_preprocess_oneline_inject` | #336 | Soundness | `logic_preprocess.mll:135-139,477-503` | Default `-pp-annot` rewrites `//@` to `/*@ ... */` without neutralizing `*/`, enabling comment-to-code injection (`//@ assert x == 0; // */ x = 1; /*`) where Eva/WP prove false assertions Valid. |
| `bug_logic_preprocess_sentinels_linedrop` | #337 | Soundness + Crash | `logic_preprocess.mll:47-72,119-124,170-173,365-444,496-503` | `__FC_UTF8_<n>` sentinel collisions rewrite identifiers, suppress adjacent macros, and crash `Char.chr`; `-P` silently drops first line of every contract; trailing `\` before `*/` crashes. |
| `bug_logic_lexer_hex_oct_ucn` | #338 | Soundness + Crash | `logic_lexer.mll:68-91,275,390-393,440-446,521-570` | `\x` hex escapes split left-to-right in 2-digit chunks (`'\x041' == 1025`, `L'\x1234' == 77309411380`); `\400` and `\uD800` crash; greedy UTF-8 fuses adjacent Unicode operators. |
| `bug_logic_lexer_check_merge_stack` | #339 | Soundness + Valid-Rejected | `logic_lexer.mll:15-24,297-318,425-432,474-479,511-518,627-654` | `hack_merge_tokens` eats C variable `requires` in `check requires - x < 0;` (flipping false predicate to true); lookahead double-mutates global `state_stack` and leaks across annotations. |
| `bug_logic_parser_loop_ext_drop` | #340 | Soundness | `logic_parser.mly:213-270,1490-1494,1522,1561-1594,2115-2130` | `concat_loop_assigns_allocation` shares one `bhvs2` list, silently dropping `loop assigns`/`loop allocates` across overlapping `for b1:` blocks; unloaded plugin extension as first clause drops entire contract. |
| `bug_logic_parser_unary_plus` | #341 | Soundness + Valid-Rejected | `logic_parser.mly:115-138,277-282,607,1829-1834,1957-1965` | Unary `+` erased at parse time (`sizeof(+c)` = 1 in ACSL vs 4 in C99); string label escape corrupts `'` to `\3`; polymorphic `inductive` exits type-variable scope before `indcases`. |

Every defect has live reproducers and paired controls in
[diff/live/](./diff/live/) indexed by
[diff/live/manifest.json](./diff/live/manifest.json), and closed
`refute_buggy_*` / `fixed_*_satisfies_spec` theorems in
[NegativeWitnesses.v](./rocq/NegativeWitnesses.v). See also
[../docs/PLAN_PARSER_VERIFIED.md](../docs/PLAN_PARSER_VERIFIED.md).

## Running Offline

Do not use `-v` bind mounts on Windows OneDrive. Copy sources into a writable
container path via `docker create --network=none` and `docker cp`.

### Rocq 6-Gate Verification

```sh
docker build -t parser-rocq:local -f parser-verified/docker/Dockerfile.rocq parser-verified/docker
docker create --network=none --name parser-verify parser-rocq:local bash -lc \
  "mkdir -p /tmp/work/parser-verified/diff /tmp/work/fval-verified/rocq && \
   cp -r /tmp/in_rocq /tmp/work/parser-verified/rocq && \
   cp /tmp/in_diff/diff_report.json /tmp/work/parser-verified/diff/diff_report.json && \
   cp /tmp/in_shim/zarith_shim.ml /tmp/work/fval-verified/rocq/zarith_shim.ml && \
   cd /tmp/work/parser-verified/rocq && bash verify.sh"
docker cp parser-verified/rocq parser-verify:/tmp/in_rocq
docker cp parser-verified/diff parser-verify:/tmp/in_diff
docker cp fval-verified/rocq parser-verify:/tmp/in_shim
docker start -a parser-verify
docker rm -f parser-verify
```

### 5-Part Differential Suite

Run [diff/run_diff.sh](./diff/run_diff.sh) offline inside
`framac-dropin-src:local` via `docker create --network=none` + `docker cp`,
writing [diff/diff_report.json](./diff/diff_report.json).

### Host QA

```sh
python -m pytest parser-verified/tests -n 0
python -m ruff check parser-verified
python -m ruff format --check parser-verified
python -m mypy parser-verified/tests parser-verified/diff
```
