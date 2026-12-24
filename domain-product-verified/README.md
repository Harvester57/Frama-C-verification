# DomainProduct_core: Verified Eva Domain Product, Domain Modes and Abstraction Builder

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** An abstract domain is a record of operations over a state type (lattice, extraction, assignment, havoc, assumption, scoping, call finalisation and memexec operations) parameterised by a value-domain record; the product combines two such records. The extracted instances are a map from bases to intervals, a list of equal base pairs and a taint set, with per-function read and write modes.
>
> **Central types:** `Dom` (record, `18` fields, [`ProductTypes.v`](./rocq/ProductTypes.v)); `cv_state` (definition, [`DomainInstances.v`](./rocq/DomainInstances.v)); `taint_state` (record, `2` fields, [`DomainInstances.v`](./rocq/DomainInstances.v)); `mode` (record, `2` fields, [`DomainModeLift.v`](./rocq/DomainModeLift.v)).
>
> **Limits of the model:**
>
> - Expressions and lvalues have no syntax type; extraction, assignment and assumption take a base identifier, and an assignment also takes the list of bases read by its right-hand side. (`Dom` in [`ProductTypes.v`](./rocq/ProductTypes.v))
> - A concrete state maps each base to one integer and a taint bit; offsets inside a base are not modelled. (`cst` in [`ProductTypes.v`](./rocq/ProductTypes.v))
> - The only alarm carried by an extraction answer is that the value of the base is non-zero. (`read_prop` in [`ProductTypes.v`](./rocq/ProductTypes.v))
> - The product is instantiated on three leaf domains over interval values: a base-to-interval store, an equality domain and a taint domain. ([`DomainInstances.v`](./rocq/DomainInstances.v))
>
> **Operations:** `44` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `4` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `10` class A1, `1` class B, `32` class C; `1` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `3` of the operations that analyses call received the same arguments in every counted call.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The differential script passed on `2026-12-18` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

`DomainProduct_core` is a formally verified model of the layer of Frama-C `34.0~beta` Eva that assembles the analysis abstractions (`/home/opam/.opam/5.5/lib/frama-c-eva/core/` in `framac-analysis:latest`):

- `domains/domain_product.ml`: the reduced product functor `Domain_product.Make(Left)(Right)` (product lattice, bidirectional `extract_expr` / `extract_lval` merge, `update`, `assign`, `assume`, `start_call` / `finalize_call`, scoping, `logic_assign`, `evaluate_predicate`, MemExec `relate` / `filter` / `reuse`, `Store`);
- `domains/domain_builder.ml`, `domains/domain_mode.ml`: per-function domain modes (`-eva-domains-function`) and the `Restrict` functor;
- `domains/domain_lift.ml`, `domains/domain_store.ml`: value / location / context conversions and per-statement state storage;
- `engine/abstractions.ml` with `values/value_product.ml`: the value product (`narrow_any_truth`), the cross-value `Reducer` (cvalue x sign), domain registration and `Config.configure`.

The development is Track B (Rocq `9.2.0`, Flocq `4.2.2`, upstream `coq-compcert.3.18`, OCaml `5.5.2`, Zarith `1.14`). Its `dune` theory depends read-only on `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified` and `ModelVerified`; the Rocq files import `IvalVerified` (the interval lattice `itv` with its `join` / `narrow` soundness theorems, used as the cvalue integer value) and `ModelVerified.ModelTypes` (`base_id`), the other three are build dependencies only.

## Results

- `96` theorems and `37` lemmas, `0` `Admitted`, `0` custom axioms, every theorem audited by `Print Assumptions` ([`./rocq/rocq_report.json`](./rocq/rocq_report.json)).
- Generic soundness: `prod_dom_ok` (the product of two sound domains is sound, every field of the `Abstract_domain.S` contract), `vprod_ok`, `narrow_truth_sound`, `reduce_cs_sound`, `dp_merge_sound`, `store_get_prod_sound`, `lift_dom_ok`, `restrict_assign_sound`, `restrict_start_call_sound`, `restrict_finalize_sound`, `restrict_reuse_sound`, `cfg_fixed_wraps_only_absent_top`.
- Concrete instances: a cvalue store model over `IvalVerified` intervals, an equality domain and a may-taint domain (`cvd_ok`, `eqd_ok`, `taint_dom_ok`), their products (`ce_dom_ok`, `ct_dom_ok`, `cet_dom_ok`), and the cvalue x sign value product.
- Direct CompCert `3.18` bridge: `eval_funcall_copy_effect` (exact effect of a Clight function under `ClightBigstep.eval_funcall`), `clight_restrict_copy_sound` and `clight_mode_switch_call_sound` (restricted domains across `eval_funcall` with per-function mode switching), `clight_product_extract_sound` (bidirectional reduction against `Clight.eval_expr`).
- Two live Frama-C `34.0~beta` defects, refuted in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) and reproduced in [`./diff/diff_report.json`](./diff/diff_report.json):
  - Issue `#104` (soundness): `Taint_domain.logic_assign None` keeps stale untainted facts, so `Domain_builder.Restrict` drops taint on assignments of functions where the taint domain cannot write (`taint:copy-`, `taint:copy+r`), and `!\tainted(out)` is proved for a copy of a tainted value.
  - Issue `#105` (crash + soundness): `-eva-domains-function` accepts `cvalue`; with `cvalue:f+r` the formals of `f` are never bound, a false `\initialized` alarm gets status invalid and the rest of the program is dead, with `cvalue:f+w` Eva aborts (exit `4`).
- Two design witnesses: `Function_Mode.to_string` prints `Mode.none` as `f+` (which parses back as `Mode.all`), and `Restrict` skips `leave_scope` without write permission (sound only on states with no fact on the leaving variables).

## Layout

| Path | Content |
| :--- | :--- |
| [`./rocq/ProductTypes.v`](./rocq/ProductTypes.v) | Concrete states, alarm statuses, `ValDom` / `Dom` contracts, `AbsentTop` |
| [`./rocq/ValueProduct.v`](./rocq/ValueProduct.v) | `Value_product.Make`, `narrow_any_truth`, interval and sign values, cvalue x sign reducer |
| [`./rocq/DomainProduct.v`](./rocq/DomainProduct.v) | `Domain_product.Make` and its soundness, `merge`, `Domain_store` combination |
| [`./rocq/DomainInstances.v`](./rocq/DomainInstances.v) | cvalue, equality and taint leaf domains |
| [`./rocq/DomainModeLift.v`](./rocq/DomainModeLift.v) | `Domain_mode`, `Restrict`, `Config.configure`, `Domain_lift` |
| [`./rocq/DomainProductApi.v`](./rocq/DomainProductApi.v) | Extracted `DOMAIN_PRODUCT_CORE` API (`47` operations + `api_exported_ops`) |
| [`./rocq/DomainProductCompCertBridge.v`](./rocq/DomainProductCompCertBridge.v) | Direct CompCert `3.18` bridge |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | Refutations of the upstream models, verified fixes |
| [`./rocq/Extract.v`](./rocq/Extract.v) | Assumption audit and OCaml extraction |
| [`./rocq/verify.sh`](./rocq/verify.sh) | Six-gate offline verification |
| [`./diff/run_diff.sh`](./diff/run_diff.sh) | Five-part differential suite |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base |
| [`./tests/test_domain_product_verified.py`](./tests/test_domain_product_verified.py) | Host tests |

## Reproducing

Both runs are offline (`docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f`), copying the sources to `/tmp/work` inside the container.

```sh
# Proofs: image domain-product-rocq:local, from ./docker/Dockerfile.rocq
cd /tmp/work/domain-product-verified/rocq && bash verify.sh
# Differential suite: image framac-analysis:latest
cd /tmp/work/domain-product-verified/diff && bash run_diff.sh
```

`verify.sh` needs the sibling directories `ival-verified/`, `fval-verified/`, `offsetmap-verified/`, `cvalue-verified/` and `model-verified/` next to `domain-product-verified/`.

The differential suite checks `52` C99 oracle records and `127` snippet records (seed `42`, `60` snippets) against `148` live Eva runs (`74` per part: `cvalue` alone, and `6` domain combinations x `6` domain modes, each with and without `-eva-slevel 10`), the live reproducers of `#104` and `#105` with their controls, and the extracted core (Parts D and E). The modes include a domain enabled on a caller only (`d:h_twice`, whose callee writes a global with the domain off) and on a callee only (`d:h_loop+`), the two configurations that make `Restrict` start from its `None` state.

## Scope

Not modelled: the `Offsm_value` component of the value product (the cross-value reduction proved is cvalue x sign), the location product (`Locations_product`) and context product, and a semantic obligation for `relate` (only the structural `prod_relate_covers`). `ok_reuse` assumes the cached output already covers the concrete output; the cache-hit argument itself is proved in `memexec-verified/`. The local image `domain-product-rocq:local` used for the runs was tagged from `model-rocq:local`, whose layers before `LABEL` are the ones of [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq); that Dockerfile itself was not rebuilt.
