# Host driver for validate_patch.sh (issue #198 fix validation).
#
#   pwsh eva-glue-verified/patches/run_validation.ps1 -UnifiedWorktree <path> [-Scratch <dir>] [-SkipUnified]
#
# Stages a minimal copy of the tree (dropin-integration/, the 7 *-verified/rocq
# cores used by the drop-in builds, eva-glue-verified/patches/, the unified
# harness of the unified-dropin worktree and its committed baseline report),
# then runs two offline ephemeral containers in parallel (docker create
# --network=none + docker cp + docker start + docker cp + docker rm -f; never
# bind mounts):
#   eg-val-main  validate_patch.sh ... main     (stock Frama-C)
#   eg-val-uni   validate_patch.sh ... unified  (patches and reinstalls Frama-C)
# and assembles eva-glue-verified/patches/patch_validation_report.json on the host.
param(
    [Parameter(Mandatory = $true)][string]$UnifiedWorktree,
    [string]$Scratch = (Join-Path ([IO.Path]::GetTempPath()) 'eg-val'),
    [string]$Image = 'framac-dropin-src:local',
    [switch]$SkipUnified
)
$ErrorActionPreference = 'Stop'
$Root = (Resolve-Path (Join-Path $PSScriptRoot '../..')).Path
$Stage = Join-Path $Scratch 'stage/tree'
$Out = Join-Path $Scratch 'out'
Remove-Item -Recurse -Force (Join-Path $Scratch 'stage'), $Out -ErrorAction SilentlyContinue
New-Item -ItemType Directory -Force $Stage, $Out | Out-Null

Copy-Item -Recurse (Join-Path $Root 'dropin-integration') (Join-Path $Stage 'dropin-integration')
foreach ($d in 'ival', 'fval', 'builtins-float', 'inout-sign', 'equality', 'taint', 'symbolic-locs') {
    New-Item -ItemType Directory -Force (Join-Path $Stage "$d-verified") | Out-Null
    Copy-Item -Recurse (Join-Path $Root "$d-verified/rocq") (Join-Path $Stage "$d-verified/rocq")
}
New-Item -ItemType Directory -Force (Join-Path $Stage 'eva-glue-verified') | Out-Null
Copy-Item -Recurse (Join-Path $Root 'eva-glue-verified/patches') (Join-Path $Stage 'eva-glue-verified/patches')
Copy-Item -Recurse (Join-Path $UnifiedWorktree 'dropin-integration/unified_patch') (Join-Path $Stage 'unified_patch_src')
$Baseline = Join-Path $UnifiedWorktree 'dropin-integration/reports/unified_dropin_report.json'
Copy-Item $Baseline (Join-Path $Stage 'unified_dropin_report.baseline.json')
Get-ChildItem -Recurse -Directory $Stage -Include '_build', '__pycache__', '.git' | Remove-Item -Recurse -Force
Get-ChildItem -Recurse -File $Stage -Include '*.vo', '*.vos', '*.vok', '*.glob', '*.aux' | Remove-Item -Force
$Tar = Join-Path $Scratch 'stage.tar'
tar.exe -cf $Tar -C (Join-Path $Scratch 'stage') tree

$modes = @('main')
if (-not $SkipUnified) { $modes += 'unified' }
$names = @{}
foreach ($m in $modes) {
    $n = if ($m -eq 'main') { 'eg-val-main' } else { 'eg-val-uni' }
    docker rm -f $n 2>$null | Out-Null
    $cmd = "mkdir -p /tmp/work /tmp/out && tar xf /tmp/stage.tar -C /tmp/work && bash /tmp/work/tree/eva-glue-verified/patches/validate_patch.sh /tmp/work/tree /tmp/out/$m $m"
    docker create --network=none --name $n $Image bash -c $cmd | Out-Null
    docker cp $Tar "${n}:/tmp/stage.tar"
    docker start $n | Out-Null
    $names[$m] = $n
}
foreach ($m in $modes) {
    $n = $names[$m]
    $rc = docker wait $n
    docker logs $n *> (Join-Path $Out "$m.console.log")
    docker cp "${n}:/tmp/out/$m" (Join-Path $Out $m)
    docker rm -f $n | Out-Null
    Write-Host "[run_validation] $m exit $rc"
}

# Merge both output dirs and assemble the report on the host.
$Merged = Join-Path $Out 'merged'
New-Item -ItemType Directory -Force $Merged | Out-Null
foreach ($m in $modes) { Copy-Item -Recurse -Force (Join-Path $Out "$m/*") $Merged }
$Report = Join-Path $PSScriptRoot 'patch_validation_report.json'
python (Join-Path $PSScriptRoot 'validate_patch.py') assemble --out-dir $Merged --baseline-unified $Baseline `
    --patch (Join-Path $PSScriptRoot 'fix_198_and_adapters.patch') --report $Report `
    --generated (Get-Date -Format 'yyyy-MM-dd')
docker ps -a --format '{{.Names}}' | Select-String '^eg-val-'
