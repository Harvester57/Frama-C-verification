# VerKer Offline WP, RTE, E-ACSL, and Isolated Eva Benchmark Track

This companion track evaluates vanilla Frama-C `35.0~~dev` against `frama-c-verified` on the pinned [`evdenis/verker`](https://github.com/evdenis/verker) Linux kernel library corpus (`35` WP-proved functions and `4` WP-hard fixtures), while keeping the pinned 19-target baseline in [`./corpus_manifest.json`](./corpus_manifest.json) unchanged.

## Provenance and Licensing

- **Upstream repository:** `https://github.com/evdenis/verker`
- **Pinned commit:** `8d2757738390fd5ab66b6d39335cc71466bb9d16` (`2026-09-21`)
- **Archive SHA-256:** `6c839d9ce023fd94b9f0704a97e7af8e70ea3489bdab830854e6ac4b19a9975f`
- **License & non-vendoring policy:** `GPL-3.0` (derived from Linux kernel `GPL-2.0` library functions). Zero VerKer source files are vendored in this repository; [`./Dockerfile.verker`](./Dockerfile.verker) downloads and SHA-256-verifies the pinned tarball into `framac-verker-corpus:local` at image build time, and all benchmark runs execute strictly offline (`--network=none`).
- **Manifest & scripts:** [`./verker_manifest.json`](./verker_manifest.json), [`./analyze_verker_bench.py`](./analyze_verker_bench.py), [`./run_verker_bench.sh`](./run_verker_bench.sh), [`./tests/test_verker_bench.py`](./tests/test_verker_bench.py).
- **Axiom disclosure:** Five of the `35` proved targets (`_parse_integer_fixup_radix`, `hex2bin`, `skip_spaces`, `strcasecmp`, `strim`) transitively include VerKer headers carrying `76` unproved ACSL `axiom`s (`ctype.h`, `hex2bin.h`). The remaining `30` proved targets are axiom-free; every target is tagged with `uses_unproved_axioms` in [`./verker_manifest.json`](./verker_manifest.json).

## Offline Head-to-Head Summary

Results below are recorded verbatim from [`./reports/verker_bench_report.json`](./reports/verker_bench_report.json) (vanilla `35.0~~dev` commit `9cc2d11373` vs. `frama-c-verified` commit `bf6e752019`, `WP_TIMEOUT=15s`, `Alt-Ergo 2.6.4` + `CVC5 1.1.2` + `Z3 4.13.3`):

| Profile / Metric | Vanilla Frama-C (`9cc2d11373`) | `frama-c-verified` (`bf6e752019`) | Notes |
| :--- | ---: | ---: | :--- |
| `wp-rte-proved` all-proved targets | `30 / 35` | `9 / 35` | `5` vanilla targets had `1` solver timeout each at `15s` (`strncat`, `strnchr`, `strncmp`, `strncpy`, `strnlen`) |
| `wp-rte-proved` WP goals proved | `6,708 / 6,713` | `869 / 869` | Exact goal-for-goal parity on all `9` targets not including `strlen.h` |
| `WP_UNSOUND` diagnostic targets | `0 / 35` | `0 / 9` parsed | Checked against VerKer's `WP_UNSOUND` pattern list |
| Isolated `-wp-smoke-tests` passed | `35 / 35` (`0` failed) | `9 / 9` parsed (`0` failed) | Run separately from canonical WP goal counting |
| `DUMMY_MAIN` native boundary tests | `35 / 35` | `35 / 35` | Compiled with `gcc -Wall -Werror -fno-builtin` |
| Isolated `-e-acsl` translation OK | `7 / 35` | `7 / 35` | Identical pass/fail set across both binaries |
| Isolated `-eva` on `FUZZ_MAIN` OK | `17 / 20` | `4 / 20` | Strictly decoupled from WP (never chained into `-wp`) |

### Key Findings

1. **`frama-c-verified` `ghost:bad-use` regression on VerKer ghost lemma functions (`26 / 35` targets):**
   - Every target transitively including `strlen.h` (`match_string`, `skip_spaces`, `stpcpy`, `strcasecmp`, `strcat`, `strchr`, `strchrnul`, `strcmp`, `strcpy`, `strcspn`, `strim`, `strlcat`, `strlcpy`, `strlen`, `strncat`, `strnchr`, `strncmp`, `strncpy`, `strnlen`, `strnstr`, `strpbrk`, `strrchr`, `strreplace`, `strsep`, `strspn`, `sysfs_streq`) exited with `rc=1` on `frama-c-verified` (`bf6e752019`) with `[kernel:ghost:bad-use] Ghost code breaks CFG starting at: /*@ ghost size_t i = (size_t)0; */` inside `elim_valid_str` and sibling ghost lemma functions.
   - The same root cause explains the drop in isolated Eva runs (`17` vanilla vs. `4` verified) on `FUZZ_MAIN` targets that include `strlen.h`.
   - All `9` non-`strlen.h` targets (`_parse_integer_fixup_radix`, `hex2bin`, `kstrtobool`, `memchr`, `memcmp`, `memcpy`, `memmove`, `memscan`, `memset`) achieved identical WP goal counts (`869 / 869`), `0` unsound diagnostics, and `9 / 9` smoke-test passes on both builds.
2. **WP-hard regression fixtures (`4` targets):**
   - `ctype` (`108 / 115`), `memchr_inv` (`10 / 20`), and `strscpy` (`8 / 39`, `4` `WP_UNSOUND` diagnostics) produced identical counts on vanilla and verified.
   - `bsearch` emitted `20 / 25` on vanilla vs. `19 / 27` on verified (`+2` generated obligations).
3. **External VC proof-checking stress suite:**
   - The companion stress suite [`../wp-why3-proofcheck/verker_stress/runner.py`](../wp-why3-proofcheck/verker_stress/runner.py) runs the fail-closed Wave 1 `mlw_sync` preflight gate, canonical 12-`.mlw` overlay, Tier 1 direct Rocq `9.2` VC replay, and Tier 2 CVC5 ALF / Z3 proof-DAG checking over VerKer targets inside `framac-certc:local` (report: [`../wp-why3-proofcheck/reports/verker_stress_report.json`](../wp-why3-proofcheck/reports/verker_stress_report.json)).

## External Slicer Evaluation (`extricate`)

VerKer extracts standalone `.c`/`.h` function pairs from Linux kernel trees using `extricate` from [`evdenis/spec-utils`](https://github.com/evdenis/spec-utils) (commit `ce0ba5ace03bf18d03068ebb7a8976ff48894d4a`, `GPL-2.0`, Perl/CPAN). Because `spec-utils` is `GPL-2.0` and requires Perl/CPAN tooling tailored to Linux Kbuild trees, it is not vendored into this repository; use it externally when slicing kernel reproducers, while keeping in-repo slicers in zero-dependency Python (such as [`./harnesses/sqlite/build_sqlite_slice.py`](./harnesses/sqlite/build_sqlite_slice.py)).

## Reproducing Offline

1. Build the pinned corpus image once (verifies archive SHA-256):
   ```powershell
   docker build -t framac-verker-corpus:local -f realworld-benchmark/Dockerfile.verker realworld-benchmark
   ```
2. Run strictly offline (`--network=none` + `docker cp`, zero `-v` bind mounts):
   ```powershell
   git -C ../frama-c-verified archive --format=tar verified-main -o verified_fork.tar
   $cid = docker create --network=none -e BENCH_JOBS=4 -e WP_TIMEOUT=15 framac-verker-corpus:local bash /tmp/driver.sh
   docker cp driver.sh "${cid}:/tmp/driver.sh"
   docker cp realworld-benchmark "${cid}:/tmp/src_bench"
   docker cp verified_fork.tar "${cid}:/tmp/verified_fork.tar"
   docker start -a $cid
   docker cp "${cid}:/tmp/work/out/verker_bench_report.json" realworld-benchmark/reports/verker_bench_report.json
   docker rm -f $cid
   ```
3. Run host QA tests:
   ```powershell
   $env:PYTHONIOENCODING = "utf-8"
   python -m pytest realworld-benchmark/tests/test_verker_bench.py
   ```
