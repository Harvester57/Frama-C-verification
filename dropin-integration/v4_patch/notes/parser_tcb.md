# Parser_core Unified Drop-In v4 -- TCB Audit and Verification Notes

This document audits the wiring of [`../../../parser-verified/`](../../../parser-verified/) (`Parser_core`, Stage 45, 264 proved statements across 11 Rocq 9.2 files, 0 `Admitted`, 0 custom axioms) into Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`) via [`../patches/parser.patch`](../patches/parser.patch).

## 1. File Boundary Audit

[`../patches/parser.patch`](../patches/parser.patch) touches strictly 8 files under `src/kernel/internals/parsing/`:

1. `src/kernel/internals/parsing/clexer.mll`
2. `src/kernel/internals/parsing/cparser.mly`
3. `src/kernel/internals/parsing/lexerhack.ml`
4. `src/kernel/internals/parsing/lexerhack.mli`
5. `src/kernel/internals/parsing/logic_lexer.mll`
6. `src/kernel/internals/parsing/logic_parser.mly`
7. `src/kernel/internals/parsing/logic_preprocess.mll`
8. `src/kernel/internals/parsing/parse_env.ml`

Neither `src/kernel/dune` nor `src/lib/dune` is modified; `Frama_c_verified_v4_cores.Parser_core_rocq` is visible directly via the `frama-c.fclib` re-export added by [`../patches/lib_reexport.patch`](../patches/lib_reexport.patch).

## 2. Routed `Frama_c_verified_v4_cores.Parser_core_rocq` Symbols (#331--#341)

When this layer was built, every proved decision algorithm across all 11 live issues was routed through `Frama_c_verified_v4_cores.Parser_core_rocq`. Since then the dummy-glue call sites that `ledger/wiring_audit.json` flags have been removed from the patch: each row lists the symbols the patch still uses, and a row whose symbols were all removed reads "none: fix informed by a verified model".

| Issue | Upstream File(s) | Routed `Parser_core_rocq` Symbol(s) | Purpose |
| --- | --- | --- | --- |
| `#331` | `clexer.mll` | `api_scan_comment_or_annot`, `api_scan_linedir_filename`, `api_scan_ghost_else`, `api_step_oneline_ghost` | Prevents `/*@*/` code deletion, `#line "foo\\"` multi-line code swallow, `/*@ ghostelse */` out-of-bounds crash, and `//@ ghost ... //@` one-line ghost state leak. |
| `#332` | `clexer.mll` | `api_decode_utf8_codepoints`, `api_decode_c_hex_escape` | Decodes UTF-8 wide string/char literals (`L"..."`, `L'...'`) into Unicode codepoints; rejects uppercase `\X` escapes and checks hex escape bounds in arbitrary-precision `Z` without 64-bit wraparound. |
| `#333` | `cparser.mly`, `clexer.mll`, `lexerhack.{ml,mli}` | `api_parse_param_paren` | Disambiguates ISO C99 6.7.5.3p11 `int (T)` parameter declarations against the live scoped `lh_env` so typedef names in parentheses produce abstract function-pointer parameters instead of named `int T` parameters. |
| `#334` | `cparser.mly` | `api_attach_ghost_spec` | Rejects dropped `SPEC` contracts on `typedef`/`ONLYTYPEDEF` declarations with `wkey_annot_error`, and wraps multi-statement leading ghost sequences under a statement contract into a single ghost block (`in_ghost_block`). |
| `#335` | `clexer.mll`, `cparser.mly`, `parse_env.ml` | `api_lh_empty`, `api_lh_push`, `api_lh_pop`, `api_lh_add_type`, `api_lh_add_ident`, `api_lh_classify`, `api_lh_enter_typedef`, `api_lh_exit_typedef`, `api_lh_is_typedef`, `api_scan_line_ref` | Replaces the defective global `lexicon` / single-bool `typedef_decl` with the verified pure-functional `lh_env` stack; balances `ghost_parameter` and C99 `for`-init scopes; replaces the `Parse_env` `#line` regex with `api_scan_line_ref`. |
| `#336` | `logic_preprocess.mll` | `api_pp_emit_oneline` | Reconstructs preprocessed `//@` annotations as single-line `//@` comments instead of `/*@ ... */`, preventing `*/` comment-to-code injection under default `-pp-annot`. |
| `#337` | `logic_preprocess.mll` | `api_pp_encode_utf8`, `api_pp_decode_utf8`, `api_pp_strip_line_directive`, `api_pp_close_annot_comment` | Replaces colliding `__FC_UTF8_<n>` sentinels with the collision-free `~`-hex codec, conditionally strips only `#`-prefixed linemarkers (preserving the first contract line under `-P`), and prevents trailing `\` in `annot_comment` from splicing `annot_end`. |
| `#338` | `logic_lexer.mll` | `api_lex_acsl_hex_escape`, `api_acsl_char_list_value`, `api_lex_acsl_oct_escape`, `api_lex_acsl_simple_escape`, `api_lex_acsl_ucn`, `api_lex_utf8_step`, `api_decode_utf8_codepoints`, `api_scan_linedir_filename` | Evaluates `\x` hex escapes as single base-16 values (narrow and wide `L'\x1234'`), bounds-checks octal escapes (`\400`) and UCNs (`\uD800`) without `Char.chr`/`Uchar.of_int` crashes, rejects invalid simple escapes, and splits adjacent UTF-8 operators one codepoint at a time. |
| `#339` | `logic_lexer.mll` | `step_state_verified`, `can_merge_polarity_requires` | Tracks ACSL ternary/header lexer state in a resettable per-annotation state stack, restores state around `CHECK`/`ADMIT` lookahead, and blocks merging `check requires` when followed by an expression continuation (`check requires - x < 0;`). |
| `#340` | `logic_parser.mly` | `api_concat_loop_assigns_alloc` | Tracks separate remaining behavior lists for `loop assigns` and `loop allocates` across overlapping `for b:` blocks, and preserves function contracts that begin with an unloaded plugin extension clause. |
| `#341` | `logic_parser.mly` | `api_escape_acsl_label`, `api_parse_inductive_cases` | Prevents unary `+` erasure (`sizeof(+c)` no longer collapses to `sizeof(c)`), fixes string-label quote escaping (`'` -> `\'`, not `\3`), and keeps polymorphic inductive type variables in scope across `indcases`. |

Total distinct `Parser_core_rocq` symbols called in [`../patches/parser.patch`](../patches/parser.patch): **34**.

## 3. Syntactic Plumbing, Candid Boundaries, and Remaining TCB

- **Byte-string and interner shims:** Each patched module includes thin OCaml adapters converting between OCaml `string` and `Parser_core_rocq.bstring` (`Z.t list`) and interning identifier/behavior strings to `Z.t` IDs.
- **LALR(1) `for`-scope lookahead (`cparser.mly`, `#335`):** Because Menhir fetches 1-token lookahead before reducing a `statement`, `for_annotated_statement` routes block bodies through `main_block` (matching upstream's existing `function_def` pattern) so the `for`-init `Lexerhack` frame pops before `}` is shifted and before the subsequent identifier is lexed.
- **Polymorphic inductive case inheritance (`logic_parser.mly`, `#341`):** Keeping outer `tvars` in `Logic_env` during `indcases` requires `ne_tvar_list` to accept `TYPENAME` (`tvar_name`) so cases that explicitly re-list `<a...>` (e.g. `tests/spec/polymorphic_inductive.i`) continue to parse; outer `tvars` not explicitly listed on a case are inherited into `LDinductive_def` so downstream `logic_typing.ml` (outside the patch file boundary) binds them.
- **Unary `+` representation (`logic_parser.mly`, `#341`):** Because `Logic_ptree.unop` and `logic_typing.ml` are outside `src/kernel/internals/parsing/*` and have no `Uplus` constructor, `PLUS lexpr_inner` emits `PLbinop (0, Badd, $2)`, a fix informed by a verified model (`Parser_core_rocq.mk_unary_plus`, which maps unary `+` to `AEUnop (AUPlus, _)`; its dummy-glue call was removed from the patch). This preserves arithmetic values and precedence while preventing `sizeof(+c)` from silently evaluating to `sizeof(c) == 1`.
- **Extracted `pop_lex_state` precedence quirk (`logic_lexer.mll`, `#339`):** In `parser_core_rocq.ml` (extracted read-only from `LogicLexerCore.v`), the pattern `_ :: (_ :: _ as tl)` in `pop_lex_state` extracts as popping two elements instead of one when a parenthesized expression appears inside a ternary branch (`c ? f(x) : g(x)`). Because `parser-verified/` is read-only on this branch, `logic_lexer.mll` routes `?`, `:`, `;`, and opening brackets through `PC.step_state_verified`, pops exactly one frame in `pop_one_state` on `)`, `}`, `]`, and `|]`, and resets `at_header := true` on top-level `}` (`List.length !lex_state <= 1`) so `check lemma` immediately after `axiomatic { ... }` merges cleanly (verified on `plugins/wp/tests/wp_acsl/poly.c`).
- **One-line ghost newline rewind (`clexer.mll`, `#331`):** `annot_one_line_logic` invokes `PC.api_step_oneline_ghost (is_oneline_ghost ()) true` and rewinds `\n` only when exiting an active one-line ghost annotation (`was_oneline_ghost && not still_oneline_ghost`), using `make_annot ~one_line:true` on ordinary `//@` annotations so upstream column numbers stay exact across all suites.
- **`SPEC` before C `LABEL` (`cparser.mly`, `#334`):** Frama-C's upstream `tests/spec/{stmt_contract.i,label_scope_bts1536.i,bts0440.i}` explicitly distinguish contracts attached before a label (`before_label`) from contracts attached after a label (`after_label`) and require labels to remain visible in the enclosing statement scope rather than being wrapped in a fresh inner `BLOCK`. Consequently, `parser.patch` calls `api_attach_ghost_spec` (D4b), and its D4a fix is informed by a verified model (`api_attach_decl_spec`, whose dummy-glue call was removed), while leaving `SPEC` + `LABEL` in place for upstream ACSL compatibility.
- **Macro `~` escaping (`logic_preprocess.mll`, `#337`):** To keep `~` balanced through `gcc -E` macro expansion, `logic_preprocess.mll` encodes both non-ASCII bytes and `~` via `api_pp_encode_utf8` across macro bodies, annotations, and annotation comments, and decodes via `api_pp_decode_utf8`.
- **Remaining TCB:** OCaml 5.5.2 compiler/runtime, ocamllex, Menhir, Zarith `1.14`, `zarith_shim.ml` (121 LoC), Dune, `gcc -E`, Alt-Ergo, unpatched Frama-C kernel/Eva/WP modules outside `src/kernel/internals/parsing/*`, and the thin OCaml adapters above.

## 4. Offline Docker Verification Results (`--network=none`)

Verified offline on `framac-dropin-src:local` (Frama-C `35.0~~dev`, commit `438c6df4c2`) using [`../reproducers/parser/check_parser.py`](../reproducers/parser/check_parser.py) (`-wp-cache none` on all WP runs) with `non_eva_patch/apply_non_eva_patch.sh` + `v4_patch/apply_v4_patch.sh --only parser`:

| Configuration | Defect Checks (`#331`--`#341`) | Paired Controls | Crashes | Timeouts |
| --- | --- | --- | --- | --- |
| Native (`438c6df4c2`) | `0 / 26` sound (all 11 issues reproduce) | `25 / 25` sound | `4` | `0` |
| Patched (`non_eva_patch` + `parser.patch`) | `26 / 26` sound (11 / 11 issues fixed) | `25 / 25` sound | `0` | `0` |

## 5. Upstream `ptests` Regression Comparison (`tests/syntax` and `tests/spec`)

Compared native vs. patched (`non_eva_patch` + `parser.patch`) across all **3,162** text result files in `tests/syntax` and `tests/spec`:

- **Overall:** `3,155 / 3,162` (`99.78%`) byte-identical; `7` changed files; **0 unexpected regressions**, **0 crashes**, **0 timeouts**.
- **`tests/spec` (`1,006 / 1,010` identical, `4` changed):**
  1. `abrupt.0.res.log` -- inherited from `non_eva_patch` (`-simplify-cfg`, `#245`).
  2. `bts0283.0.res.log` -- inherited from `non_eva_patch` (`cabs2cil`, `#243`).
  3. `assigns_array.0.res.log` -- benign behavior-clause print order (`for bar` before `for foo`) from `#340` `api_concat_loop_assigns_alloc`.
  4. `precedence.0.res.log` -- intended `#341` unary `+` preservation (`(3 - (0 + 2)) + 2 == 3` instead of erasing `+2` to `2`).
- **`tests/syntax` (`2,150 / 2,152` identical, `2` changed):**
  1. `line_number.0.res.log` -- intended `#336` preservation of `//@ assert \result == 0;` at exact line `6` (`make_annot` defers `E.newline ()` until the next `Clexer.initial` call so `line_number.c:6` stays exact while `tests/spec/import_errors.0` remains byte-identical).
  2. `ghost_else_bad.2.res.log` -- same `User Error: syntax error` before or at token `else`; deferred one-line newline causes diagnostic span to show `lines 48-49` (both `//@ ensures \true ;` and `else`).
