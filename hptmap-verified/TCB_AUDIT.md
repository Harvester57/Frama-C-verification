# Trusted Computing Base Audit: `Hptmap_core` (`hptmap-verified`)

Stage A formally verifies a pure big-endian Patricia tree map and set core
(`Hptmap_core`) matching Frama-C `35.0~~dev` (`framac-dropin-src:local`,
commit `438c6df4c2`) `Hptmap` / `Hptset` semantics with parametric `O(1)`
subtree-sharing (`fast_eq`) and weak-table hash-consing hooks (`intern`).
This document candidly states what the proofs establish, what the proof
checker and extraction rely on, and what remains outside the formal boundary.

## 1. Proof Checker, Libraries, and Extraction Stack

- **Track B stack**: Rocq `9.2.0` (`rocq-core`, `coq-core`), `rocq-stdlib`
  `9.2.0`, `coq-flocq` `4.2.2`, `coq-compcert` `3.18`, OCaml `5.5.2`, and
  Zarith `1.14`, built from [./docker/Dockerfile.rocq](./docker/Dockerfile.rocq)
  with byte-identical pre-`LABEL` `RUN` layers shared with sibling Track B
  domains ([../specialized-plugins-verified/docker/Dockerfile.rocq](../specialized-plugins-verified/docker/Dockerfile.rocq)).
- **Zero-axiom core**: All 10 `.v` modules depend exclusively on Rocq's core
  and `Stdlib` (`ZArith`, `Bool`, `List`, `Lia`). Every top-level theorem
  (`130 / 130`) is verified `Closed under the global context` by
  `Print Assumptions` in [./rocq/Extract.v](./rocq/Extract.v) and audited by
  Gate 3 of [./verify.sh](./verify.sh).
- **Zarith shim**: [./rocq/zarith_shim.ml](./rocq/zarith_shim.ml) is
  byte-identical to
  [../fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml)
  (verified by Gate 1 of [./verify.sh](./verify.sh) and
  [./tests/test_hptmap_verified.py](./tests/test_hptmap_verified.py)).
  `Z.testbit` is extracted inline in [./rocq/Extract.v](./rocq/Extract.v) via
  `Zarith_shim.z_ltb`, `Zarith_shim.z_shiftr`, `Zarith_shim.z_land`, and
  `Zarith_shim.z_eqb` (avoiding shadowing by Rocq's local `module Z` while
  preserving exact total Rocq `Z.testbit` semantics across all signed and
  unbounded integers and keeping `zarith_shim.ml` identical repo-wide).
- **Extraction hygiene**: Gate 4 of [./verify.sh](./verify.sh) checks that
  freshly extracted
  [./rocq/extracted/hptmap_core_rocq.ml](./rocq/extracted/hptmap_core_rocq.ml),
  [./rocq/extracted/hptmap_core_rocq.mli](./rocq/extracted/hptmap_core_rocq.mli)
  (from [./rocq/Extract.v](./rocq/Extract.v), linked by Frama-C),
  [./rocq/extracted/hptmap_diff_rocq.ml](./rocq/extracted/hptmap_diff_rocq.ml)
  and
  [./rocq/extracted/hptmap_diff_rocq.mli](./rocq/extracted/hptmap_diff_rocq.mli)
  (from [./rocq/ExtractDiff.v](./rocq/ExtractDiff.v), linked by the
  differential harness) are byte-identical to the committed files and contain
  zero `Obj.magic`, zero `assert false`, zero `==`, zero mutable references
  (`ref`, `:=`, `mutable`), zero `Rdefinitions`, and zero `Classical`. It also
  checks that both `.v` files state the same extraction directives and that
  every definition of `hptmap_core_rocq.{ml,mli}` appears verbatim in
  `hptmap_diff_rocq.{ml,mli}`, so the harness runs the definitions Frama-C
  links.

## 2. Axiom Audit Summary

- **130 / 130 `Theorem`s** (`+ 61` helper `Lemma`s = `191` proved statements
  across `6,189` LoC in `10` `.v` files) are **Closed under the global
  context** (zero axioms of any kind -- no `Stdlib.Reals`, no classical logic,
  no functional extensionality, no custom axioms).
- **0 `Admitted`**, **0 `admit`/`Abort`**, **0 top-level
  `Variable`/`Hypothesis`/`Context`**, **0 solver cache files**, and LF ASCII
  encoding across every Rocq and OCaml file.

## 3. Parametric `fast_eq` and `intern` Trust Boundary

To keep the extracted OCaml core 100% pure (zero physical equality `==`, zero
mutable weak tables, zero `Obj.magic`), `Hptmap_core` abstracts both subtree
sharing and hash-consing as explicit pure higher-order parameters:

1. **Parametric `fast_eq` precondition**: Every binary/lattice combinator
   (`pt_merge`, `pt_join`, `pt_generic_join`, `pt_inter`, `pt_diff`,
   `pt_widen`, `pt_is_included`, `pt_equal`, `pt_compare`, `pt_intersects`,
   and `ps_*`) is proved sound under the hypothesis:
   `forall t1 t2, fast_eq t1 t2 = true -> forall k, pt_find k t1 = pt_find k t2`
   (and `val_fast_eq v1 v2 = true -> v1 = v2` where applicable).
   At runtime in OCaml, [./diff/hc_hptmap.ml](./diff/hc_hptmap.ml) supplies
   OCaml physical equality `(==)` (or `Ephemeron`-backed unique-tag equality).
   Because `t1 == t2` implies structural equality of immutable OCaml heap
   values, `pt_find k t1 = pt_find k t2` holds for all `k`. Relying on OCaml
   runtime immutability of extracted `ptree` values and soundness of `(==)` is
   part of the OCaml adapter TCB (not formalized inside Rocq).
2. **Parametric `intern` precondition**: Every `*_hc` operation takes a
   node-interning function `intern : 'v ptree -> 'v ptree` and is proved sound
   under `forall t, intern t = t` (extensional identity). In
   [./diff/hc_hptmap.ml](./diff/hc_hptmap.ml), `intern` uses OCaml stdlib
   `Weak.Make` with `O(1)` child physical equality `(==)` and `O(1)`
   depth-bounded structural hashing (`node_hash`) -- zero `Obj.magic`.
   By induction over `*_hc` constructors, every child of a newly built
   `Branch` is already canonical, and `Weak.Make.merge` only returns a
   previously interned node whose `Leaf`/`Branch` fields are equal under
   `Z.equal`, `V.equal`, and child `(==)`. Correctness of `V.equal` and
   `V.hash` (that `V.equal x y` implies `x = y` and `V.hash x = V.hash y`)
   and OCaml `Weak.Make` / `Ephemeron.K1` runtime behavior sit inside the
   adapter TCB.

## 4. What Is Outside the Formal Boundary

- **OCaml compiler, runtime, GC, and Zarith C/GMP bindings**: Standard Track B
  TCB (`ocamlopt 5.5.2`, `zarith 1.14`, `libgmp`). Note that `nat`-extracted
  `pt_cardinal` / `ps_cardinal` uses OCaml `int` (63-bit signed on 64-bit
  hosts), which cannot overflow in practice on in-memory trees but is not
  overflow-checked in Rocq.
- **Frama-C kernel `State` / `Datatype` / `Project` integration**: Upstream
  Frama-C `Hptmap.Make` wires hash-consing tables into Frama-C's project
  state and marshaling descriptors (`State_builder`, `Structural_descr`,
  `PersistentCache` / `TemporaryCache`). `Hptmap_core` verifies the purely
  functional Patricia tree data structure, canonicality, combinators, lattice
  laws, and set specialization; Stage B drop-in adapters handle project
  lifecycle and caching integration.
- **Upstream Frama-C `Hptmap` source**: Upstream `hptmap.ml` / `hptset.ml`
  (Frama-C `35.0~~dev`, commit `438c6df4c2`) are validated empirically via
  [./diff/diff_harness.ml](./diff/diff_harness.ml), while the four confirmed
  upstream defects (`HPT-01` .. `HPT-04`, GitHub `#416` .. `#419`) are both
  reproduced live in [./diff/diff_report.json](./diff/diff_report.json) and
  formally refuted/fixed in
  [./rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v).

## 5. Named Limitations of the Frama-C-Facing Surface

[./rocq/Extract.v](./rocq/Extract.v) names the operations that the patched
Frama-C `Hptmap` and `Hptset` call
([../dropin-integration/hptmap_kernel_patch/](../dropin-integration/hptmap_kernel_patch/README.md)).
Three cases stay outside a plain call-and-return use of an extracted function:

- **`pt_max_binding` and `pt_fold_rev`**: no module under Frama-C's `src/` or
  `plugins/` calls `Hptmap_sig`'s `max_binding` or `fold_rev`. Both are
  extracted by [./rocq/ExtractDiff.v](./rocq/ExtractDiff.v) only, keep their
  proofs in [./rocq/HptTreeOps.v](./rocq/HptTreeOps.v), and are run by the
  differential harness. The adapter implements `max_binding` and `fold_rev`
  as native traversals of the verified tree, which `Hptmap_sig` requires.
- **`pt_comp_prefixes`**: Eva calls it through
  `Cvalue_domain.distinct_subpart` (`plugins/eva/src/domains/cvalue/cvalue_domain.ml`,
  used by `plugins/eva/src/partitioning/partitioning_index.ml`).
  `Hptmap_sig.comp_prefixes : t -> t -> unit` returns the prefix that
  `pt_comp_prefixes` computes inside the exception `Found_prefix`, so the
  calling function returns `()` and a measurement of returned values does not
  see the result.
- **`pt_prefix_match`**: only `pretty_prefix` calls it, and only the
  `debug_msg` lines of `comp_prefixes` call `pretty_prefix`. `debug_msg` prints
  when `Hptmap.set_debug true` was called, which the kernel does for the debug
  category `hptmap` at debug level `1` or more
  (`src/kernel/services/plugin_entry_points/kernel.ml`); otherwise it formats
  with `Pretty_utils.nullprintf`, which does not call the printer.
  The default analyses therefore never reach it. With the debug category
  enabled, an Eva run that partitions states reaches it: on the standalone
  patched build of 2026-12-15, `frama-c prefix_debug.c -eva -eva-slevel 20
  -kernel-msg-key hptmap -kernel-debug 1` printed the `PREF` lines of
  `comp_prefixes`, and printed none without the last two options, for

  ```c
  int a, b, c;
  volatile int v;
  int main(void) {
    for (int i = 0; i < 10; i++) {
      if (v) a = i; else b = i;
      c += a + b;
    }
    return c;
  }
  ```
