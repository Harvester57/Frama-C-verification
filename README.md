# Frama-C Formal Verification of Abstract Domains

Machine-checked formal verification of Frama-C Eva's core numerical abstract domains (`Ival_core` and `Fval_core`, modeled on Frama-C `34.0~beta`), with native OCaml `5.5` extraction, CompCert `3.17` C99 semantics bridges, formal refutations of 6 real Frama-C `34.0~beta` bugs, live differential validation against `Frama_c_kernel`, and real compiled C99 (`gcc` and `clang`) ground-truth oracles.

---

## Verified Domains

| Domain | Directory | Prover Stack | Exported Ops | Proved Statements | CompCert `3.17` Bridge | Bugs Refuted & Fixed | Live Frama-C Diff | C99 `gcc`/`clang` Oracle |
| :--- | :--- | :--- | ---: | ---: | :--- | ---: | :--- | :--- |
| **`Ival_core`** (Integer congruence intervals) | [`./ival-verified/`](./ival-verified/README.md) | Cameleer + Why3 (Track A) & Rocq `9.3.0` (Track B) | 32 | `245` goals / `1,643` VCs (Track A); `284` statements, `0` axioms (Track B) | `56` theorems across 8/16/32/64 bits (`Integers.Make`) | 3 (`complement_under`, `c_rem`, `backward_mult_int_left`) | `20,641` cases, `0` failures (`243` Frama-C unsound) | `44,679` records, `110,746` checks/track, `0` failures |
| **`Fval_core`** (IEEE-754 `binary32`/`binary64` intervals) | [`./fval-verified/`](./fval-verified/README.md) | Rocq `9.3.0` + Flocq `4.2.2` | 45 | `445` statements (`199` Theorems + `246` Lemmas), `0` custom axioms | `46` theorems + `63` lemmas across `Float32` & `Float` (`Floats.v`) | 3 (`backward_cast`, `backward_add`, `backward_sub`) | `20,537` cases, `0` failures (`9` Frama-C unsound, `30` crashes) | `33,877` records, `119,644` checks, `0` failures |

---

## Repository Layout

- [`./ival-verified/`](./ival-verified/README.md) — Dual-track formal verification of `Int_interval` / `Ival` (arithmetic, casts, comparisons, backward ops, bitwise/shifts/bit-extraction), CompCert `3.17` integer bridge, negative witnesses, and head-to-head comparison ([`./ival-verified/COMPARISON.md`](./ival-verified/COMPARISON.md)).
- [`./fval-verified/`](./fval-verified/README.md) — Formal verification of `Float_interval` / `Fval` (`Single` binary32 and `Double` binary64, `-0.0 < +0.0` total order, subnormals, `+/-inf`, `NaN`, arithmetic, comparisons, backward ops, casts), CompCert `3.17` `Floats` bridge, negative witnesses, audited IEEE-754 shims, and TCB audit ([`./fval-verified/TCB_AUDIT.md`](./fval-verified/TCB_AUDIT.md)).
- [`./pyproject.toml`](./pyproject.toml) — Pytest, Ruff, and mypy configuration for the host and Docker test suites.

---

## Quick Start (Windows PowerShell)

### 1. Host Unit Tests & Linters

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest -n auto
python -m ruff check ival-verified/tests fval-verified/tests
python -m ruff format --check ival-verified/tests fval-verified/tests
python -m mypy ival-verified/tests fval-verified/tests
```

### 2. Build Verification Images (One-Time)

```powershell
docker build -f ival-verified/docker/Dockerfile.cameleer -t ival-cameleer:local ival-verified
docker build -f ival-verified/docker/Dockerfile.rocq -t ival-rocq:local ival-verified
docker build -f fval-verified/docker/Dockerfile.rocq -t fval-rocq:local fval-verified
```

### 3. Full Offline Proof + Live Frama-C Differential Integration Suite

The live differential tests run inside a Frama-C `34.0~beta` container (default `FRAMAC_IMAGE=framac-analysis:latest`, override via `$env:FRAMAC_IMAGE="..."`):

```powershell
$env:PYTHONIOENCODING="utf-8"
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest -n 3
Remove-Item Env:FRAMAC_DOCKER_TESTS
```
