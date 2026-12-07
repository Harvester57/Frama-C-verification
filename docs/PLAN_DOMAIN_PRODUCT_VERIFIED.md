# Plan: `DomainProduct_core` (`domain-product-verified/`)

Status: `COMPLETED` (branch `claude/domain-product-verified`).

## Goal

Formally verify the Frama-C `34.0~beta` Eva layer that builds the analysis abstractions: `domains/domain_product.ml`, `domains/domain_builder.ml`, `domains/domain_lift.ml`, `domains/domain_mode.ml`, `domains/domain_store.ml` and `engine/abstractions.ml` (with `values/value_product.ml`), hunt for live defects across multi-domain combinations and per-function domain modes, and track each confirmed defect in a GitHub issue.

## Steps

| Step | Status | Output |
| :--- | :--- | :--- |
| Read the upstream sources in `framac-analysis:latest` | done | Line references in each `.v` header |
| Live bug hunt (`-eva-domains-function`, products, cross-domain combinations, slevel, recursion unrolling) | done | Issues `#104`, `#105` |
| Contracts and value product | done | [`../domain-product-verified/rocq/ProductTypes.v`](../domain-product-verified/rocq/ProductTypes.v), [`../domain-product-verified/rocq/ValueProduct.v`](../domain-product-verified/rocq/ValueProduct.v) |
| Domain product, store | done | [`../domain-product-verified/rocq/DomainProduct.v`](../domain-product-verified/rocq/DomainProduct.v) |
| Leaf instances | done | [`../domain-product-verified/rocq/DomainInstances.v`](../domain-product-verified/rocq/DomainInstances.v) |
| Modes, `Restrict`, configuration, lift | done | [`../domain-product-verified/rocq/DomainModeLift.v`](../domain-product-verified/rocq/DomainModeLift.v) |
| API and extraction | done | [`../domain-product-verified/rocq/DomainProductApi.v`](../domain-product-verified/rocq/DomainProductApi.v), [`../domain-product-verified/rocq/Extract.v`](../domain-product-verified/rocq/Extract.v) |
| CompCert `3.18` bridge | done | [`../domain-product-verified/rocq/DomainProductCompCertBridge.v`](../domain-product-verified/rocq/DomainProductCompCertBridge.v) |
| Negative witnesses | done | [`../domain-product-verified/rocq/NegativeWitnesses.v`](../domain-product-verified/rocq/NegativeWitnesses.v) |
| `verify.sh` (6 gates) | done, 6/6 | [`../domain-product-verified/rocq/rocq_report.json`](../domain-product-verified/rocq/rocq_report.json) |
| `run_diff.sh` (5 parts) | done, passed | [`../domain-product-verified/diff/diff_report.json`](../domain-product-verified/diff/diff_report.json) |
| README, TCB audit, host tests | done | [`../domain-product-verified/README.md`](../domain-product-verified/README.md), [`../domain-product-verified/TCB_AUDIT.md`](../domain-product-verified/TCB_AUDIT.md) |

## Defects

| Issue | Class | Summary |
| :--- | :--- | :--- |
| `#104` | Soundness | `Taint_domain.logic_assign None` is the identity, so `Restrict` assignments without write permission keep stale untainted facts |
| `#105` | Crash + Soundness | `-eva-domains-function` accepts `cvalue`; `f+r` gives a false invalid alarm and dead code, `f+w` aborts |

Hunt results that were not new: the recursion soundness defects observed with octagon and equality (`#22`, `#32`) also show without domain modes. Upstream packaging of `#104` and `#105` is left to the owner (`upstream-drafted`).

## Integration

On `main`, after merging: add `domain-product-verified/tests` to `testpaths` and `src` in the root `pyproject.toml` and a row in the root `README.md`. This branch does not touch them.
