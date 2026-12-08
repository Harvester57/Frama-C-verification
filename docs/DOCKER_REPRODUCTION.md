# Offline Docker Verification and Reproduction Guide

Back to [repository overview](../README.md).

All proof and extraction toolchains are pinned inside reproducible Dockerfiles and executed offline (`--network=none`). All Track B Dockerfiles share identical `RUN` layers before `LABEL`, so Docker reuses the cached Rocq/Flocq/CompCert/OCaml/Zarith layers across stages.

## 1. Build Verification Images (One-Time)

```powershell
docker build -f ival-verified/docker/Dockerfile.cameleer -t ival-cameleer:local ival-verified
docker build -f ival-verified/docker/Dockerfile.rocq -t ival-rocq:local ival-verified
docker build -f fval-verified/docker/Dockerfile.rocq -t fval-rocq:local fval-verified
docker build -f offsetmap-verified/docker/Dockerfile.rocq -t offsetmap-rocq:local offsetmap-verified
docker build -f cvalue-verified/docker/Dockerfile.rocq -t cvalue-rocq:local cvalue-verified
docker build -f octagons-verified/docker/Dockerfile.rocq -t octagons-rocq:local octagons-verified
docker build -f model-verified/docker/Dockerfile.rocq -t model-rocq:local model-verified
docker build -f engine-verified/docker/Dockerfile.rocq -t engine-rocq:local engine-verified
docker build -f gauges-verified/docker/Dockerfile.rocq -t gauges-rocq:local gauges-verified
docker build -f rich-engine-verified/docker/Dockerfile.rocq -t rich-engine-rocq:local rich-engine-verified
docker build -f equality-verified/docker/Dockerfile.rocq -t equality-rocq:local equality-verified
docker build -f multidim-verified/docker/Dockerfile.rocq -t multidim-rocq:local multidim-verified
docker build -f memexec-verified/docker/Dockerfile.rocq -t memexec-rocq:local memexec-verified
docker build -f multidim-glue-verified/docker/Dockerfile.rocq -t multidim-glue-rocq:local multidim-glue-verified
docker build -f bitwise-offsm-verified/docker/Dockerfile.rocq -t bitwise-offsm-rocq:local bitwise-offsm-verified
docker build -f subdivided-eval-verified/docker/Dockerfile.rocq -t subdivided-eval-rocq:local subdivided-eval-verified
docker build -f taint-verified/docker/Dockerfile.rocq -t taint-rocq:local taint-verified
docker build -f builtins-mem-verified/docker/Dockerfile.rocq -t builtins-mem-rocq:local builtins-mem-verified
docker build -f symbolic-locs-verified/docker/Dockerfile.rocq -t symbolic-locs-rocq:local symbolic-locs-verified
docker build -f logic-eval-verified/docker/Dockerfile.rocq -t logic-eval-rocq:local logic-eval-verified/docker
docker build -f init-scoping-verified/docker/Dockerfile.rocq -t init-scoping-rocq:local init-scoping-verified
docker build -f partitioning-verified/docker/Dockerfile.rocq -t partitioning-rocq:local partitioning-verified
docker build -f traces-verified/docker/Dockerfile.rocq -t traces-rocq:local traces-verified
docker build -f mthread-verified/docker/Dockerfile.rocq -t mthread-rocq:local mthread-verified
docker build -f domain-product-verified/docker/Dockerfile.rocq -t domain-product-rocq:local domain-product-verified
docker build -f builtins-float-verified/docker/Dockerfile.rocq -t builtins-float-rocq:local builtins-float-verified
docker build -f eval-transfer-verified/docker/Dockerfile.rocq -t eval-transfer-rocq:local eval-transfer-verified
docker build -f inout-sign-verified/docker/Dockerfile.rocq -t inout-sign-rocq:local inout-sign-verified
docker build -f apron-glue-verified/docker/Dockerfile.rocq -t apron-glue-rocq:local apron-glue-verified
docker build -f logic-eval-ext-verified/docker/Dockerfile.rocq -t logic-eval-ext-rocq:local logic-eval-ext-verified
docker build -f numerors-verified/docker/Dockerfile.rocq -t numerors-rocq:local numerors-verified
docker build -f eva-infra-verified/docker/Dockerfile.rocq -t eva-infra-rocq:local eva-infra-verified
docker build -f wp-qed-verified/docker/Dockerfile.rocq -t wp-qed-rocq:local wp-qed-verified
docker build -f eacsl-verified/docker/Dockerfile.rocq -t eacsl-rocq:local eacsl-verified
docker build -f cil-verified/docker/Dockerfile.rocq -t cil-rocq:local cil-verified
docker build -f rte-verified/docker/Dockerfile.rocq -t rte-rocq:local rte-verified
docker build -f eva-glue-verified/docker/Dockerfile.rocq -t eva-glue-rocq:local eva-glue-verified
docker build -f kernel-spec-verified/docker/Dockerfile.rocq -t kernel-spec-rocq:local kernel-spec-verified
docker build -f wp-vc-verified/docker/Dockerfile.rocq -t wp-vc-rocq:local wp-vc-verified
docker build -f wp-region-why3-verified/docker/Dockerfile.rocq -t wp-region-why3-rocq:local wp-region-why3-verified/docker
docker build -f acsl-typing-verified/docker/Dockerfile.rocq -t acsl-typing-rocq:local acsl-typing-verified/docker
docker build -f cil-transform-verified/docker/Dockerfile.rocq -t cil-transform-rocq:local cil-transform-verified/docker
docker build -f wp-backend-verified/docker/Dockerfile.rocq -t wp-backend-rocq:local wp-backend-verified/docker
docker build -f from-pdg-slicing-verified/docker/Dockerfile.rocq -t from-pdg-slicing-rocq:local from-pdg-slicing-verified/docker
docker build -f eacsl-ext-verified/docker/Dockerfile.rocq -t eacsl-ext-rocq:local eacsl-ext-verified
docker build -f parser-verified/docker/Dockerfile.rocq -t parser-rocq:local parser-verified/docker
docker build -f specialized-plugins-verified/docker/Dockerfile.rocq -t specialized-plugins-rocq:local specialized-plugins-verified/docker
```

## 2. Re-Run Offline Proofs Directly (No Frama-C Image Required)

Per [`../AGENTS.md`](../AGENTS.md) Section 2, `-v` host bind mounts can hang under Docker Desktop's Docker VMM on OneDrive paths, so every offline run uses `docker create --network=none` + `docker cp` + `docker start -a` + `docker rm -f`, and copies the inputs into a writable path (`/tmp/work`) inside the container. The commands below mirror the offline jobs in each domain's test suite; add a `docker cp "${cid}:/tmp/work/rocq/rocq_report.json" <domain>/rocq/rocq_report.json` before `docker rm` to refresh a checked-in report.

```powershell
# Ival_core Track B (Rocq 9.2 + CompCert 3.18 bridge + OCaml extraction, ~29s)
$cid = docker create --network=none --entrypoint bash ival-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && bash /tmp/work/rocq/verify.sh"
try {
  docker cp ival-verified "${cid}:/tmp/src"
  docker start -a $cid
} finally {
  docker rm -f $cid | Out-Null
}

# Fval_core (Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 bridge + OCaml extraction, ~51s)
$cid = docker create --network=none --entrypoint bash fval-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && bash /tmp/work/rocq/verify.sh"
try {
  docker cp fval-verified "${cid}:/tmp/src"
  docker start -a $cid
} finally {
  docker rm -f $cid | Out-Null
}

# Offsetmap_core (Rocq 9.2 + CompCert 3.18 Memdata/Memory bridge + OCaml extraction, ~32s)
$cid = docker create --network=none --entrypoint bash offsetmap-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && bash /tmp/work/rocq/verify.sh"
try {
  docker cp offsetmap-verified "${cid}:/tmp/src"
  docker start -a $cid
} finally {
  docker rm -f $cid | Out-Null
}

# Ival_core Track A (Cameleer + GOSPEL + Why3 SMT, ~10 min)
$cid = docker create --network=none --entrypoint bash ival-cameleer:local -lc `
  "cp -r /tmp/src /tmp/work && WHY3_WORKERS=6 bash /tmp/work/cameleer/verify.sh"
try {
  docker cp ival-verified "${cid}:/tmp/src"
  docker start -a $cid
} finally {
  docker rm -f $cid | Out-Null
}
```

`Cvalue_core` and `Octagons_core` build as multi-theory dune workspaces that also need their sibling `IvalVerified`, `FvalVerified` (and, for `Cvalue_core`, `OffsetmapVerified`) theories copied into the container. Use the exact `docker cp` recipe in [`../octagons-verified/README.md`](../octagons-verified/README.md) (Section 2 of its reproducible commands) and the offline Docker integration job in [`../cvalue-verified/tests/test_cvalue_verified.py`](../cvalue-verified/tests/test_cvalue_verified.py) (run through Section 4 below). `Model_core` needs all four sibling theories: stage `model-verified/` together with `ival-verified/rocq`, `fval-verified/rocq`, `offsetmap-verified/rocq` and `cvalue-verified/rocq`, copy the staging directory to `/tmp/src` in `model-rocq:local`, and run `cp -r /tmp/src /tmp/work && cd /tmp/work/model-verified/rocq && bash verify.sh` (exact recipe in Section 2 of the reproducible commands of [`../model-verified/README.md`](../model-verified/README.md), and the offline job in [`../model-verified/tests/test_model_verified.py`](../model-verified/tests/test_model_verified.py)). `Engine_core` needs all five sibling theories (the four above plus `model-verified/rocq`), staged next to `engine-verified/` and run in `engine-rocq:local` with `cp -r /tmp/src /tmp/work && cd /tmp/work/engine-verified/rocq && bash verify.sh` (exact recipe in Section 2 of the reproducible commands of [`../engine-verified/README.md`](../engine-verified/README.md), and the offline job in [`../engine-verified/tests/test_engine_verified.py`](../engine-verified/tests/test_engine_verified.py)). `Gauges_core` is staged like `Model_core`, with the same four sibling theories next to `gauges-verified/`, and run in `gauges-rocq:local` with `cp -r /tmp/src /tmp/work && cd /tmp/work/gauges-verified/rocq && bash verify.sh` (exact recipe in the reproducible commands of [`../gauges-verified/README.md`](../gauges-verified/README.md), and the offline job in [`../gauges-verified/tests/test_gauges_verified.py`](../gauges-verified/tests/test_gauges_verified.py)). `RichEngine_core` needs all seven sibling theories (`ival-verified/rocq` through `engine-verified/rocq`) staged next to `rich-engine-verified/`, and runs in `rich-engine-rocq:local` with `cp -r /tmp/src /tmp/work && cd /tmp/work/rich-engine-verified/rocq && bash verify.sh` (exact recipe in Section 2 of [`../rich-engine-verified/README.md`](../rich-engine-verified/README.md), and the offline job in [`../rich-engine-verified/tests/test_rich_engine_verified.py`](../rich-engine-verified/tests/test_rich_engine_verified.py)). `Equality_core`, `Multidim_core`, and `MemExec_core` are staged like `Engine_core`, with the five value/memory sibling theories (`ival-verified/rocq` through `model-verified/rocq`) next to `equality-verified/`, `multidim-verified/`, or `memexec-verified/`, and run in `equality-rocq:local`, `multidim-rocq:local`, or `memexec-rocq:local` (exact recipes in [`../equality-verified/README.md`](../equality-verified/README.md), [`../multidim-verified/README.md`](../multidim-verified/README.md), and [`../memexec-verified/README.md`](../memexec-verified/README.md)). `MultidimGlue_core` stages those same five theories plus `multidim-verified/rocq` next to `multidim-glue-verified/` and runs in `multidim-glue-rocq:local` (see [`../multidim-glue-verified/README.md`](../multidim-glue-verified/README.md)). `BitwiseOffsm_core`, `Taint_core`, `BuiltinsMem_core`, `SymbolicLocs_core`, `LogicEval_core`, `InitScoping_core`, `Traces_core`, `Mthread_core`, `DomainProduct_core`, `BuiltinsFloat_core`, `InoutSign_core`, `ApronGlue_core`, `Numerors_core`, and `EvaInfra_core` stage the five value/memory sibling theories (`ival-verified/rocq` through `model-verified/rocq`) next to their respective domain directories, `LogicEvalExt_core` stages `ival-verified/rocq` and `fval-verified/rocq`, `WpQed_core`, `Eacsl_core`, `WpRegionWhy3_core`, `AcslTyping_core`, `CilTransform_core`, `FromPdgSlicing_core`, `EacslExt_core`, `Parser_core`, and `SpecializedPlugins_core` build standalone on `wp-qed-rocq:local`, `eacsl-rocq:local`, `wp-region-why3-rocq:local`, `acsl-typing-rocq:local`, `cil-transform-rocq:local`, `from-pdg-slicing-rocq:local`, `eacsl-ext-rocq:local`, `parser-rocq:local`, and `specialized-plugins-rocq:local` (staging `fval-verified/rocq` only for shim byte-identity checks; see [`../wp-qed-verified/README.md`](../wp-qed-verified/README.md), [`../eacsl-verified/README.md`](../eacsl-verified/README.md), [`../wp-region-why3-verified/README.md`](../wp-region-why3-verified/README.md), [`../acsl-typing-verified/README.md`](../acsl-typing-verified/README.md), [`../cil-transform-verified/README.md`](../cil-transform-verified/README.md), [`../from-pdg-slicing-verified/README.md`](../from-pdg-slicing-verified/README.md), [`../eacsl-ext-verified/README.md`](../eacsl-ext-verified/README.md), [`../parser-verified/README.md`](../parser-verified/README.md), and [`../specialized-plugins-verified/README.md`](../specialized-plugins-verified/README.md)), while `SubdividedEval_core`, `Partitioning_core`, and `EvalTransfer_core` stage those five plus `engine-verified/rocq` (see each domain's `README.md` for its exact staged replay command).

## 3. Full Offline Proof + Live Frama-C Differential Integration Suite

Runs all host checks plus offline Cameleer/Rocq proof replay and live Frama-C `34.0~beta` differential + `gcc`/`clang` C99 oracle validation inside `$env:FRAMAC_IMAGE` (default `framac-analysis:latest`):

```powershell
$env:PYTHONIOENCODING="utf-8"
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest -n 3
Remove-Item Env:FRAMAC_DOCKER_TESTS
```
