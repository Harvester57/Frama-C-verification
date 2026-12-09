# Per-Core TCB Audit: `SpecializedPlugins_core` Part 1 (`Aorai`, `Instantiate`, `ACSL-Importer`, `#342`--`#358`)

This note audits the live Frama-C wiring of Part 1 of [`../../../specialized-plugins-verified/README.md`](../../../specialized-plugins-verified/README.md) (`416` proved statements across the combined core: `212` Theorems + `204` Lemmas, `0` `Admitted`, `0` custom axioms) inside [`../patches/specialized_aorai_inst_imp.patch`](../patches/specialized_aorai_inst_imp.patch).

## 1. OCaml Call-Site Routing (`patches/specialized_aorai_inst_imp.patch`)

All 17 defects (`SP-01`--`SP-17`, `#342`--`#358`) route directly through `Frama_c_verified_v5_cores.Specialized_plugins_core_rocq` (`71` distinct Rocq symbols across `21` files in `plugins/{aorai,instantiate,acsl-importer}/src/`):

| Issue | Defect ID | Plugin & file(s) | Routed `Specialized_plugins_core_rocq` symbol(s) |
| :--- | :--- | :--- | :--- |
| `#342` | `SP-01` | `aorai/src/logic_simplification.ml` | `api_aorai_swap_rel`, `RLt`, `ATVar` |
| `#343` | `SP-02` | `aorai/src/logic_simplification.ml` | `api_aorai_simplify_clauses`, `aorai_neg_lit`, `LitRel`, `REq`, `ATVar`, `ATConst` |
| `#344` | `SP-03` | `aorai/src/logic_simplification.ml` | `api_aorai_positive_call_ret`, `LitCall`, `LitNotCall` |
| `#345` | `SP-04` | `aorai/src/aorai_utils.ml` | `api_b3_not`, `B3True`, `B3False`, `B3Undef`, `eval_rel`, `RLt`, `RLe`, `RGt`, `RGe`, `REq`, `RNe` |
| `#346` | `SP-05` | `aorai/src/data_for_aorai.ml` | `api_aorai_included_range`, `RUnbounded` |
| `#347` | `SP-06` | `aorai/src/aorai_dataflow.ml` | `api_aorai_exit_loops` |
| `#348` | `SP-07` | `aorai/src/aorai_utils.ml` | `api_aorai_post_guard`, `api_aorai_loop_inv_label`, `ACRel`, `LblPre`, `LblLoopEntry`, `act_var`, `pg_label` |
| `#349` | `SP-08` | `aorai/src/data_for_aorai.ml`, `yaparser.mly` | `api_aorai_default_trans`, `tr_actions` |
| `#350` | `SP-09` | `aorai/src/aorai_utils.ml` | `api_aorai_sync_step`, `aa_states`, `tr_src`, `ACTrue`, `EvCall`, `sr_state` |
| `#351` | `SP-10` | `instantiate/src/basic_blocks.{ml,mli}`, `string/mem_utils.{ml,mli}`, `string/memmove.ml` | `api_inst_memmove_post` |
| `#352` | `SP-11` | `instantiate/src/string/memset.ml` | `api_inst_memset_aligned`, `api_inst_memset_byte_val`, `CTBool`, `CTArray` |
| `#353` | `SP-12` | `instantiate/src/string/memcmp.ml` | `api_inst_memcmp_iff`, `CTFloat`, `CTChar`, `CTBool`, `CTInt`, `CTStruct`, `CTUnion`, `CTFun`, `CTVoid` |
| `#354` | `SP-13` | `instantiate/src/stdlib/basic_alloc.ml`, `stdlib/calloc.ml` | `api_inst_never_allocable`, `api_inst_calloc_count`, `CTInt` |
| `#355` | `SP-14` | `instantiate/src/transform.ml`, `string/mem_utils.ml` | `api_inst_can_specialize`, `sc_op`, `OpMemcpy`, `ArgValueOf` |
| `#356` | `SP-15` | `acsl-importer/src/transform.ml` | `api_acsl_unroll_for`, `SFor`, `SAssign`, `SContinue`, `EConst` |
| `#357` | `SP-16` | `acsl-importer/src/paste.ml` | `api_acsl_resolve_var`, `ag_name`, `al_name`, `af_tu`, `LinkExtern`, `LblPre0` |
| `#358` | `SP-17` | `acsl-importer/src/paste.ml`, `import.ml` | `api_acsl_merge_funspec`, `api_acsl_resolve_includes`, `fs_terminates` |

## 2. TCB Boundaries & Composition Notes

- `aorai/src/aorai_utils.ml` defines `make_binop` for Aorai's own pure transition guards to fold `LAnd`/`LOr` with constant `0`/`1` directly before calling `Cil.mkBinOp_exn ~constfold:true`. This lets Aorai prune dead impossible transition branches (`cmp && 0 -> 0`, `cmp || 1 -> 1`) while `non_eva_patch/verified-non-eva.patch` soundly leaves general non-trivial `LAnd(e1, 0)` and `LOr(e1, nonzero)` unfolded to preserve potential UB per `Cil_core` (`#210`).
- `aorai/src/yaparser.mly` changes `arith_relation` from right-recursive to left-recursive so `a - b - c` parses as `(a - b) - c` per `api_aorai_parse_sub_left` (`#349`).
- `aorai/src/aorai_dataflow.ml` discovers all enclosing loops from `Kernel_function.find_all_enclosing_blocks` (innermost to outermost) so multi-level early returns compose every exited loop's entry state in order (`#347`).
- Thin OCaml adapters marshal Frama-C CIL/ACSL terms, types, and automaton transitions to `Specialized_plugins_core_rocq`.
