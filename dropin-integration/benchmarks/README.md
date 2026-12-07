# Drop-in domain benchmark corpus

Twenty small, deterministic, input-free C99 programs for whole-program Frama-C
Eva benchmarking of the native Eva domains against the drop-in verified
domains. Every program is UB-free, uses only `<stdio.h>`, `<stdlib.h>`,
`<string.h>` and `<stdint.h>`, and ends by printing `ORACLE <global> <value>`
lines: the final concrete values of 4 to 6 integer globals that summarise the
run. Each Eva configuration must report, for each of these globals, a final
value that contains the concrete one.

## Layout

- [`./corpus/`](./corpus/): the programs `bNN_<slug>.c`, the shared header
  [`./corpus/bench.h`](./corpus/bench.h) and
  [`./corpus/manifest.json`](./corpus/manifest.json) (categories, the Eva
  options every configuration must use, measured domains of interest, oracle
  globals).
- [`./verify_corpus.sh`](./verify_corpus.sh): establishes the ground truth.
- [`./ground_truth.json`](./ground_truth.json): the record written by the last
  full run of `verify_corpus.sh`.
- [`./tools/corpus_check.py`](./tools/corpus_check.py): manifest access, ORACLE
  and Eva log checks, used by the script.
- [`./tools/eva_coverage.ml`](./tools/eva_coverage.ml): Frama-C module that
  prints per-function statement coverage after Eva.
- [`./tools/domain_probe.sh`](./tools/domain_probe.sh): informational
  measurement of each native domain's effect (table below).

## Assertions

Each program holds 3 to 10 ACSL assertions. Every C-level assertion
`/*@ assert P; */` is immediately followed by `DROPIN_CHECK(P);`, which compiles
to nothing under Frama-C (`__FRAMAC__`) and otherwise aborts with
`CHECK FAILED <file>:<line>` on stderr if `P` is false, so every assertion is
known to hold on the concrete run. The mix includes assertions cvalue alone
proves, assertions that need a domain, and assertions that stay unknown.

The taint programs (b14, b15, b16) mark their source with `/*@ taint ...; */`
and state `\tainted(x)` and `!\tainted(y)` facts without `DROPIN_CHECK`. With
this Frama-C (34.0~beta) the taint domain is a may-analysis: a positive
`\tainted(x)` is at best Unknown, while `!\tainted(y)` on clean data can be
Valid. An Unknown `!\tainted(y)` would also be assumed and remove taint
downstream, so the corpus only states `!\tainted` on data that is clean in
reality.

Observed with this Frama-C: the sign and symbolic-locations domains change
alarms (division by zero, out-of-bounds index) but not the status of an ACSL
assertion on the same lvalue. Assertions that need symbolic locations are
therefore written on a copy (`q = t[k].qty; assert q > 0;`), which the
domain makes provable; no assertion in the corpus needs the sign domain.

## Ground truth

`verify_corpus.sh` runs inside the `framac-analysis` image. For every program
it requires:

1. gcc and clang builds at `-O0` and `-O2` with
   `-std=c99 -Wall -Wextra -Werror`, exit status 0, an empty stderr, and
   byte-identical stdout made only of the manifest's ORACLE lines;
2. a clean run of a clang `-O1 -g -fsanitize=address,undefined
   -fno-sanitize-recover=all` build with the same stdout;
3. `frama-c -eva -eva-domains cvalue <eva_args>` with no Frama-C error, every
   function analysed, every statement reached (whole program and `main`), no
   Invalid assertion, and every ORACLE value contained in Eva's final value of
   the global at the end of `main`.

The last full run verified all 20 programs in 18 s inside the container
(Eva on cvalue takes 0.3 s per program, 2.3 s for b12).

Run it offline, without bind mounts:

```powershell
docker create --name dropin-bench --network=none framac-analysis:latest 'cd /tmp/bench && bash verify_corpus.sh'
docker cp dropin-integration/benchmarks dropin-bench:/tmp/bench
docker start -a dropin-bench
docker cp dropin-bench:/tmp/bench/ground_truth.json dropin-integration/benchmarks/ground_truth.json
docker rm -f dropin-bench
```

`bash verify_corpus.sh ID...` checks only the named programs and writes its
record to the work directory instead of `ground_truth.json`.

## Programs

| id | categories | eva_args | domains of interest |
|---|---|---|---|
| b01_sorting | sorting, nested loops, pointer aliasing, arrays | `-eva-slevel 50` | equality, symbolic-locations |
| b02_binary_search | searching, structs, memexec | | equality, symbolic-locations |
| b03_matrix_ops | matrix, nested loops, structs, relational division | | equality, symbolic-locations |
| b04_ring_buffer | ring buffer, pointers through structs, modulo | | equality, symbolic-locations |
| b05_string_tokens | string processing, fixed buffers, pointer arithmetic | | symbolic-locations |
| b06_bit_tricks | bit manipulation, unsigned arithmetic, sieve | | equality |
| b07_lexer_fsm | state machine, string processing | | equality |
| b08_fixed_point | fixed point, sign-sensitive, relational division | | sign |
| b09_checksums | CRC-32, CRC-16, Adler-32, Internet checksum, memexec | | equality |
| b10_stack_vm | bytecode interpreter, pointers through structs, relational division | | equality, symbolic-locations |
| b11_recursive_math | recursion, memexec, arithmetic | `-eva-slevel 20 -eva-unroll-recursive-calls 20` | sign |
| b12_recursive_search | recursion, backtracking, divide and conquer | `-eva-unroll-recursive-calls 20` | sign, equality |
| b13_quicksort | recursion, sorting, searching, structs | `-eva-slevel 50 -eva-unroll-recursive-calls 20` | symbolic-locations |
| b14_taint_packet | taint, parsing, checksums, structs | | symbolic-locations, taint |
| b15_taint_config | taint, parsing, structs | | taint |
| b16_taint_ledger | taint, structs, pointers through structs | | symbolic-locations, taint |
| b17_signal_slopes | sign-sensitive, relational division, arrays | | sign |
| b18_bucket_averages | statistics, structs, relational division | | equality, symbolic-locations |
| b19_inventory_lookup | searching, pointers into arrays, relational division | | equality, symbolic-locations |
| b20_histogram_stats | statistics, structs | `-eva-slevel 30` | sign, equality |

"Domains of interest" (the manifest's `domains_of_interest`) lists the
domains each program is written to exercise, plus every domain measured to
change its result; the bench harness runs one native/verified pair per listed
domain. The measured effect of each native domain added to cvalue, from
`tools/domain_probe.sh` (alarms / Valid assertions, Frama-C 34.0~beta):

| program | cvalue | +sign | +equality | +symbolic-locations | +taint |
|---|---|---|---|---|---|
| b01_sorting | 2/1 | 2/1 | 2/1 | 2/1 | 2/1 |
| b02_binary_search | 11/1 | 11/1 | 11/1 | 10/1 | 11/1 |
| b03_matrix_ops | 29/1 | 29/1 | 29/1 | 29/1 | 29/1 |
| b04_ring_buffer | 14/1 | 14/1 | 14/1 | 14/1 | 14/1 |
| b05_string_tokens | 29/2 | 29/2 | 29/2 | 29/2 | 29/2 |
| b06_bit_tricks | 8/1 | 8/1 | 8/1 | 8/1 | 8/1 |
| b07_lexer_fsm | 12/1 | 12/1 | 12/1 | 12/1 | 12/1 |
| b08_fixed_point | 14/1 | 13/1 | 14/1 | 14/1 | 14/1 |
| b09_checksums | 1/2 | 1/2 | 1/2 | 1/2 | 1/2 |
| b10_stack_vm | 35/1 | 35/1 | 29/1 | 28/2 | 35/1 |
| b11_recursive_math | 0/5 | 0/5 | 0/5 | 0/5 | 0/5 |
| b12_recursive_search | 7/3 | 7/3 | 7/3 | 7/3 | 7/3 |
| b13_quicksort | 0/5 | 0/5 | 0/5 | 0/5 | 0/5 |
| b14_taint_packet | 1/3 | 1/3 | 1/3 | 1/3 | 1/5 |
| b15_taint_config | 6/3 | 6/3 | 6/3 | 6/3 | 6/5 |
| b16_taint_ledger | 25/1 | 25/1 | 25/1 | 17/1 | 25/4 |
| b17_signal_slopes | 38/1 | 35/1 | 38/1 | 38/1 | 38/1 |
| b18_bucket_averages | 29/1 | 29/1 | 22/3 | 26/1 | 29/1 |
| b19_inventory_lookup | 10/1 | 10/1 | 6/1 | 4/3 | 10/1 |
| b20_histogram_stats | 8/3 | 8/3 | 8/3 | 8/3 | 8/3 |

Programs whose results no domain changes still exercise the shared engine (loops,
widening, slevel, recursion unrolling, Mem_exec) and serve as cvalue-level
regression cases. Division by values whose non-zero-ness is only known
relationally or symbolically, with a measured alarm difference, occurs in
b08, b10, b17, b18 and b19.
