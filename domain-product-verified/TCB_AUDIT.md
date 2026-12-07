# Trusted Computing Base Audit: `DomainProduct_core`

This audit states what has to be trusted for the claims of [`./README.md`](./README.md) and what was checked mechanically. Figures come from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

---

## 1. Rocq Proof and Axiom Boundary

### 1.1 Toolchain

Rocq `9.2.0`, Flocq `4.2.2`, upstream `coq-compcert.3.18`, OCaml `5.5.2`, Zarith `1.14`, pinned in [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq). Its layers before `LABEL` are byte-identical to those of `model-verified/docker/Dockerfile.rocq` (checked by the test suite). The build runs offline (`docker create --network=none`). The local image `domain-product-rocq:local` used for the recorded runs was tagged from `model-rocq:local` (same layers before `LABEL`); [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) itself was not rebuilt, to avoid downloading the toolchain again.

### 1.2 Gates of `verify.sh`

[`./rocq/verify.sh`](./rocq/verify.sh) passes 6/6 gates:

1. `source_hygiene`: no `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context` or `Abort` in the comment-stripped `.v` files; ASCII, LF, no tab; no solver cache.
2. `clean_build`: `dune build` of the five sibling theories and of `DomainProductVerified` from scratch.
3. `assumption_audit`: every theorem is under `Print Assumptions` in [`./rocq/Extract.v`](./rocq/Extract.v) and falls in one of the three allowed classes, at most the class allowed for its file.
4. `extraction_hygiene`: no `Obj.magic`, `assert false`, physical equality (`==`) or mutable state in the extracted code; the fresh extraction is byte-identical to [`./rocq/extracted/domain_product_core_rocq.ml`](./rocq/extracted/domain_product_core_rocq.ml) and its `.mli`.
5. `ocaml_compile_and_smoke`: the extraction compiles against [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (byte-identical to `fval-verified/rocq/zarith_shim.ml`), its `DOMAIN_PRODUCT_CORE` signature is checked (`48` values: `47` operations + `api_exported_ops`), and a smoke test exercises the product, the modes, both upstream bug models and their fixes.
6. `negative_witnesses_and_report`: the `WITNESS` catalogue of [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) is checked against the theorem names and [`./diff/diff_report.json`](./diff/diff_report.json) (every `bug` entry must be confirmed live), and the report is written.

### 1.3 Files

| File | Lines | Theorems | Role |
| :--- | ---: | ---: | :--- |
| [`./rocq/ProductTypes.v`](./rocq/ProductTypes.v) | 302 | 6 | Concrete states, statuses, contracts |
| [`./rocq/ValueProduct.v`](./rocq/ValueProduct.v) | 416 | 9 | Value product, `narrow_any_truth`, reducer |
| [`./rocq/DomainProduct.v`](./rocq/DomainProduct.v) | 383 | 14 | Product functor, `merge`, store |
| [`./rocq/DomainInstances.v`](./rocq/DomainInstances.v) | 521 | 8 | cvalue, equality, taint leaves |
| [`./rocq/DomainModeLift.v`](./rocq/DomainModeLift.v) | 651 | 27 | Modes, `Restrict`, configuration, lift |
| [`./rocq/DomainProductApi.v`](./rocq/DomainProductApi.v) | 271 | 13 | Extracted API |
| [`./rocq/DomainProductCompCertBridge.v`](./rocq/DomainProductCompCertBridge.v) | 250 | 7 | CompCert `3.18` bridge |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 157 | 12 | Witnesses |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 338 | 0 | Audit and extraction |

Total: `96` Theorems, `37` Lemmas, `0` `Admitted`.

### 1.4 Axiom Partition

| Class | Count | Where |
| :--- | ---: | :--- |
| Closed under the global context | `89` | Every theorem outside the bridge |
| The 4 standard `Stdlib.Reals` axioms only | `3` | Bridge theorems over `Clight.eval_expr` |
| Those 4 axioms plus CompCert's two `Events` parameters | `4` | Bridge theorems over `ClightBigstep.eval_funcall` |

The 4 axioms are `ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic` and `FunctionalExtensionality.functional_extensionality_dep`, all coming from upstream CompCert's `Floats` / `Cop` dependencies; the two parameters are `Events.external_functions_sem` and `Events.inline_assembly_sem`, declared by CompCert. No axiom or parameter is declared in `domain-product-verified/`.

### 1.5 Modelling Scope

What has to be trusted is the correspondence between the Rocq models and the upstream OCaml:

- the product operators of [`./rocq/DomainProduct.v`](./rocq/DomainProduct.v) and [`./rocq/ValueProduct.v`](./rocq/ValueProduct.v) transcribe `domain_product.ml` and `value_product.ml` operation by operation (line references in each file header);
- `Restrict` ([`./rocq/DomainModeLift.v`](./rocq/DomainModeLift.v)) transcribes `domain_builder.ml:306-648`; its no-write `assign` is the domain's `logic_assign None`, which is the upstream behaviour that issue `#104` is about;
- the leaf domains of [`./rocq/DomainInstances.v`](./rocq/DomainInstances.v) are models (sets of facts with their concretizations), not transcriptions of the upstream leaf domains; the contract `DomOk` is stronger than what some upstream domains satisfy (for instance it requires `enter_scope` to forget facts on the entering variables, which the upstream equality domain leaves to `leave_scope`);
- not modelled: the `Offsm_value` component of the value product (the reduction proved is cvalue x sign), the location and context products, and a semantic obligation for `relate`; `ok_reuse` assumes the cached output covers the concrete output, the cache-hit argument being the one of `memexec-verified/`;
- only `IvalVerified` (`itv` and its lattice theorems) and `ModelVerified.ModelTypes` (`base_id`) are imported; `FvalVerified`, `OffsetmapVerified` and `CvalueVerified` are build dependencies of the `dune` theory only;
- the concrete semantics is a store of `(value, taint)` cells; the CompCert bridge connects it to `Memory.mem` through `Mem.load Mint32` of global blocks and covers terminating `eval_funcall` of scalar `Sassign` bodies.

### 1.6 Negative Witnesses

| Class | Entry | Evidence |
| :--- | :--- | :--- |
| `bug` | `taint_mode_havoc` (`#104`) | `live_taint_mode_havoc` |
| `bug` | `cvalue_mode_scope` (`#105`) | `live_cvalue_mode_scope` |
| `design` | `fmode_none_prints_all` | formal only |
| `design` | `restrict_nowrite_scope` | formal only |

## 2. Differential Boundary

[`./diff/run_diff.sh`](./diff/run_diff.sh) trusts `gcc` and `clang` (four builds and ASan/UBSan must agree byte for byte), the Frama-C `34.0~beta` binary of `framac-analysis:latest`, and the Python checker [`./diff/diff_check.py`](./diff/diff_check.py) that parses `Frama_C_show_each_rec` lines. Soundness of a run means every concrete value recorded by the C99 oracle is inside the abstract value Eva shows for that record. Domain combinations containing `gauges` or `multidim` use the non-recursive entry points, because both domains abort on recursive calls. `148` runs cover `cvalue` alone and `6` combinations x `6` modes (global, caller-only, callee-only, read-only callee, disabled callee, write-only recursive callee), with and without `-eva-slevel 10`.
