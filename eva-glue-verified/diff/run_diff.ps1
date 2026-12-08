# Host driver for run_diff.sh (eva-glue-verified differential suite).
#
#   pwsh eva-glue-verified/diff/run_diff.ps1 [-Scratch <dir>] [-Image framac-dropin-src:local] [-NoDropin]
#
# Stages a minimal copy of the tree (eva-glue-verified/diff, rocq without
# build products, patches/fix_198_and_adapters.patch; unless -NoDropin, the
# drop-in plug-in sources dropin-integration/eva_plugins and the
# inout-sign/equality/taint/symbolic-locs/fval *-verified/rocq cores that
# build.sh compiles), then runs ONE offline ephemeral container (docker create
# --network=none + docker cp + docker start -a + docker cp + docker rm -f;
# never bind mounts), and copies diff_report.json back to
# eva-glue-verified/diff/ and the logs to <Scratch>/out.
param(
    [string]$Scratch = (Join-Path ([IO.Path]::GetTempPath()) 'eg-diff'),
    [string]$Image = 'framac-dropin-src:local',
    [switch]$NoDropin
)
$ErrorActionPreference = 'Stop'
$Root = (Resolve-Path (Join-Path $PSScriptRoot '../..')).Path
$Stage = Join-Path $Scratch 'stage/tree'
$Out = Join-Path $Scratch 'out'
Remove-Item -Recurse -Force (Join-Path $Scratch 'stage'), $Out -ErrorAction SilentlyContinue
New-Item -ItemType Directory -Force $Stage, $Out | Out-Null

$eg = Join-Path $Stage 'eva-glue-verified'
New-Item -ItemType Directory -Force (Join-Path $eg 'patches') | Out-Null
Copy-Item -Recurse (Join-Path $Root 'eva-glue-verified/diff') (Join-Path $eg 'diff')
Copy-Item -Recurse (Join-Path $Root 'eva-glue-verified/rocq') (Join-Path $eg 'rocq')
Copy-Item (Join-Path $Root 'eva-glue-verified/patches/fix_198_and_adapters.patch') (Join-Path $eg 'patches')
Remove-Item -Force (Join-Path $eg 'diff/diff_report.json') -ErrorAction SilentlyContinue
if (-not $NoDropin) {
    New-Item -ItemType Directory -Force (Join-Path $Stage 'dropin-integration') | Out-Null
    Copy-Item -Recurse (Join-Path $Root 'dropin-integration/eva_plugins') (Join-Path $Stage 'dropin-integration/eva_plugins')
    foreach ($d in 'inout-sign', 'equality', 'taint', 'symbolic-locs', 'fval') {
        New-Item -ItemType Directory -Force (Join-Path $Stage "$d-verified") | Out-Null
        Copy-Item -Recurse (Join-Path $Root "$d-verified/rocq") (Join-Path $Stage "$d-verified/rocq")
    }
}
Get-ChildItem -Recurse -Directory $Stage -Include '_build', '__pycache__', '.git' | Remove-Item -Recurse -Force
Get-ChildItem -Recurse -File $Stage -Include '*.vo', '*.vos', '*.vok', '*.glob', '*.aux', '*.cache' | Remove-Item -Force
$Tar = Join-Path $Scratch 'stage.tar'
Remove-Item -Force $Tar -ErrorAction SilentlyContinue
tar.exe -cf $Tar -C (Join-Path $Scratch 'stage') tree

$n = 'eg-diff-run'
$cmd = 'set -o pipefail; mkdir -p /tmp/work /tmp/out && tar -xf /tmp/stage.tar -C /tmp/work && ' +
       'DIFF_BUILD_DIR=/tmp/build DIFF_OUT=/tmp/out/diff_report.json ' +
       'bash /tmp/work/tree/eva-glue-verified/diff/run_diff.sh 2>&1 | tee /tmp/out/run_diff.log; rc=$?; ' +
       'cp /tmp/build/*.log /tmp/out/ 2>/dev/null; mkdir -p /tmp/out/partB /tmp/out/partC; ' +
       'cp /tmp/build/partB/*.log /tmp/out/partB/ 2>/dev/null; cp /tmp/build/partC/*.log /tmp/out/partC/ 2>/dev/null; ' +
       'cp -r /tmp/build/corpus /tmp/out/ 2>/dev/null; echo "RC=$rc" > /tmp/out/rc.txt; exit $rc'
docker rm -f $n 2>$null | Out-Null
$t0 = Get-Date
docker create --network=none --name $n $Image bash -c $cmd | Out-Null
try {
    docker cp $Tar "${n}:/tmp/stage.tar"
    docker start -a $n
    docker cp "${n}:/tmp/out/." $Out
} finally {
    docker rm -f $n | Out-Null
}
$secs = [int]((Get-Date) - $t0).TotalSeconds
$report = Join-Path $Out 'diff_report.json'
if (Test-Path $report) {
    $text = (Get-Content -Raw $report) -replace "`r", ''
    [IO.File]::WriteAllText((Join-Path $Root 'eva-glue-verified/diff/diff_report.json'), $text)
}
Write-Host "[run_diff.ps1] container runtime ${secs}s; logs in $Out; $(Get-Content (Join-Path $Out 'rc.txt'))"
