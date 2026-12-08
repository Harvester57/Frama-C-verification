# Stage 45 Plan: Parser_core (`parser-verified/`)

## Goal

Formally verify in Rocq 9.2 (Track B: `rocq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`) and differentially audit the C & ACSL lexer/parser front end of Frama-C 35.0~~dev (Bromine) (`src/kernel/internals/parsing/`, 6,882 LoC), closing the kernel front end to 100%.

## Target Upstream Modules (6,882 LoC)

| Upstream File | LoC | Verified Rocq Module(s) |
| --- | ---: | --- |
| `clexer.mll` + `clexer.mli` | 949 | [`CLexerCore.v`](../parser-verified/rocq/CLexerCore.v), [`LexerhackEnv.v`](../parser-verified/rocq/LexerhackEnv.v) |
| `cparser.mly` | 1,908 | [`CParserCore.v`](../parser-verified/rocq/CParserCore.v), [`LexerhackEnv.v`](../parser-verified/rocq/LexerhackEnv.v) |
| `logic_preprocess.mll` + `.mli` | 558 | [`LogicPreprocess.v`](../parser-verified/rocq/LogicPreprocess.v) |
| `logic_lexer.mll` + `.mli` | 711 | [`LogicLexerCore.v`](../parser-verified/rocq/LogicLexerCore.v) |
| `logic_parser.mly` | 2,310 | [`LogicParserCore.v`](../parser-verified/rocq/LogicParserCore.v) |
| `errorloc.ml` + `.mli` | 517 | [`CLexerCore.v`](../parser-verified/rocq/CLexerCore.v) |
| `lexerhack.ml` + `.mli` | 58 | [`LexerhackEnv.v`](../parser-verified/rocq/LexerhackEnv.v) |
| `parse_env.ml` + `.mli` | 109 | [`LexerhackEnv.v`](../parser-verified/rocq/LexerhackEnv.v) |
| **Total** | **6,882** | **11 Rocq modules (`ParserVerified`)** |

## Confirmed Live Upstream Defects (Issues #331 - #341)

All 11 defect groups below were reproduced live against `frama-c` `35.0~~dev (Bromine)` (and `gcc`/`clang` `-std=c99`/`-std=c11`/`-std=gnu99` where applicable) inside offline `framac-dropin-src:local` (`--network=none`) and filed immediately on `Harvester57/Frama-C-verification`:

| ID | GitHub Issue | Class | Upstream File(s) | Summary |
| --- | --- | --- | --- | --- |
| D1 | #331 | Soundness + Crash | `clexer.mll:338-340,391-405,483-487,775-781,817,891-894` | `/*@*/` greedily matches `"/*@*"`, silently deleting subsequent C code and ACSL annotations until next `*/`; `#line "foo\\"` swallows code across newlines; `//@ ghost ... //@` leaks `one_line_ghost`; `/*@ ghostelse */` crashes with `Invalid_argument`. |
| D2 | #332 | Soundness | `clexer.mll:285-294,461,544-566,797-814`, `cparser.mly:185-190` | UTF-8 wide literals `L"..."`/`L'...'` decoded byte-by-byte instead of Unicode code points; uppercase `\X` mislexed as hex escape; unchecked `Int64` wraparound bypasses hex-escape overflow check. |
| D3 | #333 | Soundness | `cparser.mly:1363-1386,1409-1421,1486-1507` | ISO C99/C11 6.7.5.3p11 violation: parameter declaration `int (T)` silently misparsed as named parameter `int T` instead of function pointer `int (*)(T)` (Eva/WP prove false `_Generic` assertion Valid). |
| D4 | #334 | Soundness | `cparser.mly:110-115,900-953,980-994,1069-1078` | `doDeclaration` silently drops `SPEC` on `typedef`/`ONLYTYPEDEF`; statement contract before multi-statement `/*@ ghost ... */` attaches only to first statement; `SPEC` on uninitialized local decl shifts onto next stmt; `SPEC` before `L:`/`case` puts jump target inside contract (Eva marks false contract Dead). |
| D5 | #335 | Valid-Rejected + Precision | `clexer.mll:217-250`, `cparser.mly:58-59,1064,1107,1135,1515-1544,1812-1824`, `parse_env.ml:54-69` | `add_type` not recorded in context stack; single-bool `typedef_decl` clobbered by nested decl; unbalanced `push_context` in `ghost_parameter`; `for`-init leaks shadowing; `Parse_env.scan_source_for_references` skips flagless/multi-flag/CRLF `#line` directives and fails to unescape `\\`. |
| D6 | #336 | Soundness | `logic_preprocess.mll:135-139,477-503` | Default `-pp-annot` rewrites `//@ ...` into `/*@ ... */` without neutralizing `*/`, enabling comment-to-code injection (`//@ assert x == 0; // */ x = 1; /*`) where Eva/WP prove false assertions Valid. |
| D7 | #337 | Soundness + Crash | `logic_preprocess.mll:47-72,119-124,170-173,365-444,496-503` | Unsanitized `__FC_UTF8_<n>`/`__ANNOT_BACKSLASH__`/`__ANNOT_CONTENT__` sentinels rewrite identifiers, suppress macro expansion after UTF-8 operators, and crash `Char.chr`/`Kernel.fatal`; unconditional `ignore (input_line file)` drops first annotation line under `-P`; trailing `\` in `annot_comment` splices `annot_end` and crashes. |
| D8 | #338 | Soundness + Crash | `logic_lexer.mll:68-91,275,390-393,440-446,521-570` | `chr` splits `\x` hex escapes left-to-right in 2-digit chunks (`'\x041'` -> 1025, `L'\x1234'` -> 77309411380, `"\x041"` -> 2 bytes); unrecognized escapes fall through to multi-char constants; unchecked `Char.chr` on `\400`..`\777` and `Uchar.of_int` on `\uD800`/`\U00110000` crash; greedy `utf8_char` fuses consecutive Unicode operators. |
| D9 | #339 | Soundness + Valid-Rejected | `logic_lexer.mll:15-24,297-318,425-432,474-479,511-518,627-654`, `logic_parser.mly:336-339,1361-1368` | `hack_merge_tokens` unconditionally merges `check`/`admit` + C identifier `requires`/`ensures`/`invariant`, silently rewriting `check requires - x < 0;` to `check requires -x < 0;`; lookahead mutates global `state_stack` twice and never resets it across annotations. |
| D10 | #340 | Soundness | `logic_parser.mly:213-270,1490-1494,1522,1561-1594,2115-2130` | `concat_loop_assigns_allocation` shares one `bhvs2` list for both `AAssigns` and `AAllocation`, silently dropping `loop assigns` or `loop allocates` across overlapping `for b:` blocks; unloaded plugin extension as first clause drops entire contract; `for b1: loop variant` silently drops `for b1:`. |
| D11 | #341 | Soundness + Valid-Rejected | `logic_parser.mly:115-138,277-282,482,607,969-974,990-994,1784-1866,1957-1965,2069` | Unary `+` erased at parse time (`sizeof(+c)` = 1 in ACSL vs 4 in C99); string label regex corrupts `'` into `\3`; `type_variables_stack`/`module_types` leak into `Logic_env` on error; polymorphic `inductive` exits type variable scope before `indcases`. |

## Architecture of `parser-verified/`

### Rocq Theory (`ParserVerified`, Track B)

1. [`ParserTypes.v`](../parser-verified/rocq/ParserTypes.v): Shared byte-string representation (`list Z`), source positions, structured `lex_err` / `res`, C & ACSL tokens, expressions, types, contracts, and decidable equality helpers.
2. [`CLexerCore.v`](../parser-verified/rocq/CLexerCore.v): Verified C99 integer/float literal lexing, `/*@*/` comment/annotation scanning, `#line` filename scanning, `//@ ghost` & `ghostelse` boundary scanning, UTF-8 wide literal decoding, and C99 `\x` hex-escape decoding (+ `_upstream` models for D1, D2).
3. [`LexerhackEnv.v`](../parser-verified/rocq/LexerhackEnv.v): Pure functional scoped typedef/identifier stack, nested `typedef_decl` stack, balanced `for` and ghost-parameter scopes, and `Parse_env` `#line` reference scanner (+ `_upstream` models for D5).
4. [`CParserCore.v`](../parser-verified/rocq/CParserCore.v): Verified C99 expression precedence/associativity parser & evaluator, ISO C99 6.7.5.3p11 parameter disambiguation (`int (T)` -> `int (*)(T)`), nested designated initializers, and declaration/statement/ghost/label contract attachment (+ `_upstream` models for D3, D4).
5. [`LogicPreprocess.v`](../parser-verified/rocq/LogicPreprocess.v): Total finite-state `-pp-annot` scanner, non-interfering `//@` preservation, collision-free delimited UTF-8/sentinel codec with proven round-trip, conditional `#line` stripping, and trailing-backslash comment escaping (+ `_upstream` models for D6, D7).
6. [`LogicLexerCore.v`](../parser-verified/rocq/LogicLexerCore.v): Verified ACSL hex/octal/char escape decoders, validated UCN scalar decoder, single-codepoint UTF-8 scanner, and pure functional `state_stack` + context-safe `check`/`admit` tokenizer (+ `_upstream` models for D8, D9).
7. [`LogicParserCore.v`](../parser-verified/rocq/LogicParserCore.v): Verified ACSL precedence/associativity parser preserving unary `+`, monotone chained-relation desugarer, separate-behavior `concat_loop_assigns_alloc`, extension-aware contract classification, quote-safe label escaping, and functional inductive type-variable scoping (+ `_upstream` models for D10, D11).
8. [`NegativeWitnesses.v`](../parser-verified/rocq/NegativeWitnesses.v): Audited `WITNESS` catalogue with closed `refute_buggy_*` and `fixed_*_satisfies_spec` theorems for all 11 defects D1-D11 (`#331`-`#341`).
9. [`ParserApi.v`](../parser-verified/rocq/ParserApi.v): Unified `api_*` exports (verified + `_upstream`) and API specification theorems.
10. [`ParserCompCertBridge.v`](../parser-verified/rocq/ParserCompCertBridge.v): Direct bridges to upstream `coq-compcert.3.18` (`Integers`, `Floats`, `Ctypes`, `Cop`) and `Flocq` (`IEEE754.Binary`) linking verified C99 literals, unary `+` integer promotion (`sizeof(+c)`), binary operators, and function-parameter pointer adjustment to CompCert semantics.
11. [`Extract.v`](../parser-verified/rocq/Extract.v): Exhaustive `Print Assumptions` audit over every top-level `Theorem` and clean OCaml extraction to [`parser_core_rocq.ml`](../parser-verified/rocq/extracted/parser_core_rocq.ml) / [`parser_core_rocq.mli`](../parser-verified/rocq/extracted/parser_core_rocq.mli) using byte-identical [`zarith_shim.ml`](../parser-verified/rocq/zarith_shim.ml).

### Verification Gates & 5-Part Differential Suite

- **6-gate [`verify.sh`](../parser-verified/rocq/verify.sh)**: source hygiene, clean offline `dune build`, strict three-class `Print Assumptions` audit, fresh extraction byte-identity & hygiene, OCaml interface & smoke test, and negative-witness cross-check writing [`rocq_report.json`](../parser-verified/rocq/rocq_report.json).
- **5-part [`diff/run_diff.sh`](../parser-verified/diff/run_diff.sh)**:
  - Part A: 4-way byte-identical + ASan/UBSan-clean C99 parser oracle (`c99_parser_oracle.c`).
  - Part B: Live reproducers + paired controls for all 11 defects (`diff/live/` + `manifest.json`).
  - Part C: Seeded C99 + ACSL corpus (`seeded_programs.py`) with 3-way comparison (C99 oracle / extracted OCaml / live `frama-c`).
  - Part D: Live OCaml kernel probe (`diff_probe_upstream.ml`, `-package frama-c.kernel`) exercising `Clexer`, `Cparser`, `Lexerhack`, `Logic_preprocess`, `Logic_lexer`, `Logic_parser`, `Errorloc`, and `Parse_env`.
  - Part E: Native OCaml extracted harness (`diff_probe_extracted.ml`) with oracle replay, defect witnesses, seeded property sweeps, mutation checks, and 100% `api_*` op coverage.
- **Host QA**: [`tests/test_parser_verified.py`](../parser-verified/tests/test_parser_verified.py), `pytest`, `ruff check`, `ruff format --check`, and `mypy`.
