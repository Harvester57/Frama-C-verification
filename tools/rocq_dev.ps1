# Offline incremental Rocq development helper (no -v bind mounts, --network=none).
# Keeps a warm container per domain with precompiled sibling theories so proof
# edits compile single .vo targets in seconds with capped error output.
#
# Usage:
#   .\tools\rocq_dev.ps1 init <domain> [-Image <image>] [-Container <name>]
#   .\tools\rocq_dev.ps1 check <domain> [File1.v File2.v ...] [-MaxLines 40] [-TimeoutSeconds 120]
#   .\tools\rocq_dev.ps1 query <domain> -File <File.v> -Query "Search Z.rem." [-Line N] [-MaxChars 1200] [-MaxEntries 15] [-IncludeStdlib]
#   .\tools\rocq_dev.ps1 goals <domain> -File <File.v> -Line <N> [-Tactic "lia."] [-ProbeTimeoutSeconds 5]
#   .\tools\rocq_dev.ps1 sync <domain>
#   .\tools\rocq_dev.ps1 log <domain> [-MaxLines 80]
#   .\tools\rocq_dev.ps1 stop <domain>
#   .\tools\rocq_dev.ps1 status

[CmdletBinding()]
param(
    [Parameter(Mandatory = $true, Position = 0)]
    [ValidateSet("init", "check", "query", "goals", "sync", "log", "stop", "status")]
    [string]$Action,

    [Parameter(Position = 1)]
    [string]$Domain = "",

    [Parameter(Position = 2, ValueFromRemainingArguments = $true)]
    [string[]]$Targets = @(),

    [string]$Image = "",
    [string]$Container = "",
    [int]$MaxLines = 40,
    [int]$TimeoutSeconds = 120,
    [string]$File = "",
    [int]$Line = 0,
    [string]$Query = "",
    [string]$Tactic = "",
    [int]$MaxChars = 1200,
    [int]$MaxEntries = 15,
    [int]$ProbeTimeoutSeconds = 5,
    [switch]$IncludeStdlib
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"
$OutputEncoding = New-Object System.Text.UTF8Encoding($false)
[Console]::OutputEncoding = New-Object System.Text.UTF8Encoding($false)

$RepoRoot = Split-Path -Parent $PSScriptRoot

function Fail([string]$Message) {
    Write-Error $Message
    exit 1
}

function Resolve-DomainName([string]$InputDomain) {
    if ([string]::IsNullOrWhiteSpace($InputDomain)) {
        Fail "Domain argument is required for action '$Action'."
    }
    $trimmed = $InputDomain.TrimEnd('/', '\')
    if (Test-Path (Join-Path $RepoRoot "$trimmed\rocq\dune")) {
        return $trimmed
    }
    $withSuffix = "$trimmed-verified"
    if (Test-Path (Join-Path $RepoRoot "$withSuffix\rocq\dune")) {
        return $withSuffix
    }
    Fail "Could not find '<domain>/rocq/dune' for '$InputDomain' under '$RepoRoot'."
}

function Get-ContainerName([string]$DomainName, [string]$Override) {
    if (-not [string]::IsNullOrWhiteSpace($Override)) {
        return $Override
    }
    $safe = ($DomainName.ToLowerInvariant() -replace '[^a-z0-9_-]', '-')
    return "rocq-dev-$safe"
}

function Resolve-DockerImage([string]$DomainName, [string]$Override) {
    if (-not [string]::IsNullOrWhiteSpace($Override)) {
        return $Override
    }
    $available = @(docker images --format "{{.Repository}}:{{.Tag}}" 2>$null)
    if ($LASTEXITCODE -ne 0 -or $available.Count -eq 0) {
        Fail "Unable to list local Docker images. Pass -Image explicitly or ensure Docker Desktop is running."
    }
    $short = $DomainName -replace '-verified$', ''
    $preferred = @(
        "frama-c-verification-track-b:local",
        "ghcr.io/harvester57/frama-c-verification-track-b:latest",
        "$short-rocq:local",
        "ival-rocq:local",
        "fval-rocq:local",
        "engine-rocq:local",
        "gauges-rocq:local"
    )
    foreach ($cand in $preferred) {
        if ($available -contains $cand) {
            return $cand
        }
    }
    $fallback = $available | Where-Object { $_ -like "*-rocq:local" } | Select-Object -First 1
    if ($fallback) {
        return $fallback
    }
    Fail "No Track B image ('frama-c-verification-track-b:local' or '*-rocq:local') found locally. Build docker/track-b-base/Dockerfile or pass -Image <image>."
}

function Parse-DuneTheory([string]$DunePath) {
    $text = Get-Content -Raw -Encoding UTF8 $DunePath
    $nameMatch = [regex]::Match($text, '\(name\s+([A-Za-z0-9_]+)\)')
    $theoriesMatch = [regex]::Match($text, '\(theories\s+([^)]+)\)')
    $name = if ($nameMatch.Success) { $nameMatch.Groups[1].Value } else { "" }
    $deps = @()
    if ($theoriesMatch.Success) {
        $deps = @($theoriesMatch.Groups[1].Value.Trim() -split '\s+' | Where-Object { $_ -ne "" })
    }
    return @{ Name = $name; Theories = $deps }
}

function Resolve-SiblingDomains([string]$DomainName) {
    # Map every repo-local Rocq theory name to its domain folder.
    $theoryMap = @{}
    $duneFiles = Get-ChildItem -Path $RepoRoot -Directory | ForEach-Object {
        $p = Join-Path $_.FullName "rocq\dune"
        if (Test-Path $p) {
            @{ Dir = $_.Name; Path = $p }
        }
    }
    foreach ($entry in $duneFiles) {
        $parsed = Parse-DuneTheory $entry.Path
        if ($parsed.Name) {
            $theoryMap[$parsed.Name] = @{
                Dir = $entry.Dir
                Theories = $parsed.Theories
            }
        }
    }

    $rootDune = Join-Path $RepoRoot "$DomainName\rocq\dune"
    $rootParsed = Parse-DuneTheory $rootDune

    $visited = New-Object System.Collections.Generic.HashSet[string]
    $ordered = New-Object System.Collections.Generic.List[string]

    function Visit-Theory([string]$TheoryName) {
        if (-not $theoryMap.ContainsKey($TheoryName)) {
            return
        }
        $info = $theoryMap[$TheoryName]
        if ($info.Dir -eq $DomainName) {
            return
        }
        if ($visited.Add($info.Dir)) {
            foreach ($dep in $info.Theories) {
                Visit-Theory $dep
            }
            $ordered.Add($info.Dir)
        }
    }

    foreach ($dep in $rootParsed.Theories) {
        Visit-Theory $dep
    }
    return @($ordered)
}

function Invoke-ContainerBash([string]$ContainerName, [string]$Script) {
    # PowerShell 5.1 may prepend UTF-8 BOM and appends CRLF when piping strings to native stdin.
    $Script | docker exec -i $ContainerName bash -c "sed '1s/^\xef\xbb\xbf//' | tr -d '\r' | bash -s" | Out-Null
    return $LASTEXITCODE
}

function Ensure-ContainerRunning([string]$ContainerName) {
    $state = docker inspect -f "{{.State.Running}}" $ContainerName 2>$null
    if ($LASTEXITCODE -ne 0 -or $state -ne "true") {
        Fail "Dev container '$ContainerName' is not running. Run '.\tools\rocq_dev.ps1 init $Domain' first."
    }
}

function Sync-DomainFiles([string]$DomainName, [string]$ContainerName) {
    $srcDir = Join-Path $RepoRoot "$DomainName\rocq"
    $stage = Join-Path ([System.IO.Path]::GetTempPath()) ("rocq-dev-sync-" + [guid]::NewGuid().ToString("N"))
    New-Item -ItemType Directory -Path $stage | Out-Null
    try {
        Copy-Item -LiteralPath (Join-Path $srcDir "dune") -Destination (Join-Path $stage "dune")
        Get-ChildItem -LiteralPath $srcDir -Filter "*.v" -File | ForEach-Object {
            Copy-Item -LiteralPath $_.FullName -Destination (Join-Path $stage $_.Name)
        }

        docker exec -u root $ContainerName bash -c "rm -rf /tmp/rocq-dev-in && mkdir -p /tmp/rocq-dev-in" | Out-Null
        if ($LASTEXITCODE -ne 0) { Fail "Failed to prepare staging directory in '$ContainerName'." }

        docker cp "$stage/." "${ContainerName}:/tmp/rocq-dev-in/" | Out-Null
        if ($LASTEXITCODE -ne 0) { Fail "Failed to docker cp '$DomainName/rocq' into '$ContainerName'." }

        # Copy only changed files so dune preserves mtimes and avoids redundant rebuilds.
        $syncCmd = @"
set -euo pipefail
dst="/tmp/rocq-dev/$DomainName"
mkdir -p "`$dst"
for f in /tmp/rocq-dev-in/*; do
  base="`$(basename "`$f")"
  if [ ! -f "`$dst/`$base" ] || ! cmp -s "`$f" "`$dst/`$base"; then
    cp -f "`$f" "`$dst/`$base"
  fi
done
for f in "`$dst"/*.v; do
  [ -e "`$f" ] || continue
  base="`$(basename "`$f")"
  if [ ! -f "/tmp/rocq-dev-in/`$base" ]; then
    rm -f "`$f"
  fi
done
"@

        $rc = Invoke-ContainerBash $ContainerName $syncCmd
        docker exec -u root $ContainerName rm -rf /tmp/rocq-dev-in | Out-Null
        if ($rc -ne 0) { Fail "Failed to sync files inside '$ContainerName'." }
    }
    finally {
        Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
    }
}

function Sync-QueryHelper([string]$ContainerName) {
    $helperSrc = Join-Path $PSScriptRoot "rocq_query.py"
    if (-not (Test-Path -LiteralPath $helperSrc)) {
        Fail "Missing query helper script: $helperSrc"
    }
    docker exec -u root $ContainerName bash -c "mkdir -p /tmp/rocq-dev-in" | Out-Null
    if ($LASTEXITCODE -ne 0) { Fail "Failed to prepare staging directory for rocq_query.py." }

    docker cp "$helperSrc" "${ContainerName}:/tmp/rocq-dev-in/_rocq_query.py" | Out-Null
    if ($LASTEXITCODE -ne 0) { Fail "Failed to docker cp rocq_query.py into '$ContainerName'." }

    $copyCmd = @"
set -euo pipefail
if [ ! -f /tmp/rocq-dev/_rocq_query.py ] || ! cmp -s /tmp/rocq-dev-in/_rocq_query.py /tmp/rocq-dev/_rocq_query.py; then
  cp -f /tmp/rocq-dev-in/_rocq_query.py /tmp/rocq-dev/_rocq_query.py
fi
"@
    $rc = Invoke-ContainerBash $ContainerName $copyCmd
    docker exec -u root $ContainerName rm -rf /tmp/rocq-dev-in | Out-Null
    if ($rc -ne 0) { Fail "Failed to stage /tmp/rocq-dev/_rocq_query.py in '$ContainerName'." }
}

function Invoke-ContainerBashCapture([string]$ContainerName, [string]$Script) {
    $prevEap = $ErrorActionPreference
    $ErrorActionPreference = "Continue"
    try {
        $raw = @($Script | docker exec -i $ContainerName bash -c "sed '1s/^\xef\xbb\xbf//' | tr -d '\r' | bash -s" 2>&1)
        $code = $LASTEXITCODE
    }
    finally {
        $ErrorActionPreference = $prevEap
    }
    $lines = @($raw | ForEach-Object { $_.ToString() })
    return @{ Code = $code; Lines = $lines }
}

function Print-CappedLog([string[]]$Lines, [int]$Limit, [string]$ContainerName) {
    $total = $Lines.Count
    if ($total -le $Limit) {
        foreach ($l in $Lines) { Write-Output $l }
    }
    else {
        $omitted = $total - $Limit
        Write-Output "... ($omitted earlier lines omitted; run '.\tools\rocq_dev.ps1 log $Domain -MaxLines 120' or inspect ${ContainerName}:/tmp/rocq-dev/last_check.log) ..."
        foreach ($l in ($Lines | Select-Object -Last $Limit)) {
            Write-Output $l
        }
    }
}

if ($Action -eq "status") {
    $rows = @(docker ps -a --filter "name=^rocq-dev-" --format "{{.Names}}`t{{.Status}}`t{{.Image}}" 2>$null)
    if ($rows.Count -eq 0) {
        Write-Output "No rocq-dev-* containers."
    }
    else {
        foreach ($r in $rows) { Write-Output $r }
    }
    exit 0
}

$DomainName = Resolve-DomainName $Domain
$ContainerName = Get-ContainerName $DomainName $Container

switch ($Action) {
    "stop" {
        $exists = docker ps -a --filter "name=^${ContainerName}$" --format "{{.Names}}" 2>$null
        if ($exists) {
            docker rm -f $ContainerName | Out-Null
            Write-Output "Stopped and removed '$ContainerName'."
        }
        else {
            Write-Output "Container '$ContainerName' does not exist."
        }
        exit 0
    }

    "log" {
        Ensure-ContainerRunning $ContainerName
        $limit = if ($PSBoundParameters.ContainsKey("MaxLines")) { $MaxLines } else { 80 }
        $logOut = @(docker exec $ContainerName bash -c "if [ -f /tmp/rocq-dev/last_check.log ]; then tail -n $limit /tmp/rocq-dev/last_check.log; else echo 'No last_check.log found.'; fi")
        foreach ($l in $logOut) { Write-Output $l }
        exit 0
    }

    "init" {
        $img = Resolve-DockerImage $DomainName $Image
        $siblings = @(Resolve-SiblingDomains $DomainName)

        $stage = Join-Path ([System.IO.Path]::GetTempPath()) ("rocq-dev-init-" + [guid]::NewGuid().ToString("N"))
        New-Item -ItemType Directory -Path $stage | Out-Null
        try {
            $dpSrc = Join-Path $RepoRoot "$DomainName\rocq\dune-project"
            $dpDst = Join-Path $stage "dune-project"
            if (Test-Path $dpSrc) {
                Copy-Item -LiteralPath $dpSrc -Destination $dpDst
            }
            else {
                [System.IO.File]::WriteAllText($dpDst, "(lang dune 3.21)`n(using rocq 0.11)`n", $OutputEncoding)
            }

            $siblingVoTargets = New-Object System.Collections.Generic.List[string]
            foreach ($sib in $siblings) {
                $sibSrc = Join-Path $RepoRoot "$sib\rocq"
                $sibDst = Join-Path $stage $sib
                New-Item -ItemType Directory -Path $sibDst | Out-Null
                Copy-Item -LiteralPath (Join-Path $sibSrc "dune") -Destination (Join-Path $sibDst "dune")
                Get-ChildItem -LiteralPath $sibSrc -Filter "*.v" -File | Where-Object { $_.Name -ne "Extract.v" } | ForEach-Object {
                    Copy-Item -LiteralPath $_.FullName -Destination (Join-Path $sibDst $_.Name)
                    $vo = $_.Name -replace '\.v$', '.vo'
                    $siblingVoTargets.Add("$sib/$vo")
                }
            }

            $domSrc = Join-Path $RepoRoot "$DomainName\rocq"
            $domDst = Join-Path $stage $DomainName
            New-Item -ItemType Directory -Path $domDst | Out-Null
            Copy-Item -LiteralPath (Join-Path $domSrc "dune") -Destination (Join-Path $domDst "dune")
            Get-ChildItem -LiteralPath $domSrc -Filter "*.v" -File | ForEach-Object {
                Copy-Item -LiteralPath $_.FullName -Destination (Join-Path $domDst $_.Name)
            }

            # Replace any prior dev container for this domain.
            $existing = docker ps -a --filter "name=^${ContainerName}$" --format "{{.Names}}" 2>$null
            if ($existing) {
                docker rm -f $ContainerName | Out-Null
            }

            docker run -d --network=none --name $ContainerName $img sleep infinity | Out-Null
            if ($LASTEXITCODE -ne 0) { Fail "Failed to start offline container '$ContainerName' from '$img'." }

            docker exec -u root $ContainerName bash -c "rm -rf /tmp/rocq-dev-stage && mkdir -p /tmp/rocq-dev-stage" | Out-Null
            if ($LASTEXITCODE -ne 0) { Fail "Failed to create /tmp/rocq-dev-stage in '$ContainerName'." }

            docker cp "$stage/." "${ContainerName}:/tmp/rocq-dev-stage/" | Out-Null
            if ($LASTEXITCODE -ne 0) { Fail "Failed to docker cp staged workspace into '$ContainerName'." }

            $prepCmd = @"
set -euo pipefail
rm -rf /tmp/rocq-dev
cp -r /tmp/rocq-dev-stage /tmp/rocq-dev
"@
            $prepRc = Invoke-ContainerBash $ContainerName $prepCmd
            docker exec -u root $ContainerName rm -rf /tmp/rocq-dev-stage | Out-Null
            if ($prepRc -ne 0) { Fail "Failed to initialize /tmp/rocq-dev in '$ContainerName'." }

            if ($siblingVoTargets.Count -gt 0) {
                $sw = [System.Diagnostics.Stopwatch]::StartNew()
                $targetArgs = ($siblingVoTargets -join " ")
                $buildCmd = @"
set -euo pipefail
cd /tmp/rocq-dev
dune build $targetArgs > /tmp/rocq-dev/last_check.log 2>&1
"@
                $rc = Invoke-ContainerBash $ContainerName $buildCmd
                $sw.Stop()
                if ($rc -ne 0) {
                    $logLines = @(docker exec $ContainerName cat /tmp/rocq-dev/last_check.log)
                    Print-CappedLog $logLines $MaxLines $ContainerName
                    exit $rc
                }
                $secs = [math]::Round($sw.Elapsed.TotalSeconds, 1)
                Write-Output "READY: $ContainerName ($img) -- precompiled $($siblings.Count) sibling theories ($($siblingVoTargets.Count) .vo files) in ${secs}s."
            }
            else {
                Write-Output "READY: $ContainerName ($img) -- no sibling theories to precompile."
            }
        }
        finally {
            Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
        }
        exit 0
    }

    "query" {
        Ensure-ContainerRunning $ContainerName
        if ([string]::IsNullOrWhiteSpace($File)) {
            Fail "Action 'query' requires -File <File.v>."
        }
        if ([string]::IsNullOrWhiteSpace($Query)) {
            Fail "Action 'query' requires -Query '<Search|About|Print|Check|Locate ...>'."
        }
        Sync-DomainFiles $DomainName $ContainerName
        Sync-QueryHelper $ContainerName

        $baseFile = [System.IO.Path]::GetFileName($File)
        if (-not $baseFile.EndsWith(".v")) {
            $baseFile = "$baseFile.v"
        }
        $queryB64 = [Convert]::ToBase64String([System.Text.Encoding]::UTF8.GetBytes($Query))
        $lineFlag = if ($Line -gt 0) { "--line $Line" } else { "" }
        $stdlibFlag = if ($IncludeStdlib) { "--include-stdlib" } else { "" }
        $qCmd = @"
set -euo pipefail
CMD_STR="`$(printf '%s' '$queryB64' | base64 -d)"
timeout --kill-after=5 $TimeoutSeconds python3 /tmp/rocq-dev/_rocq_query.py query \
  --workspace /tmp/rocq-dev \
  --file "$DomainName/$baseFile" \
  --cmd "`$CMD_STR" \
  $lineFlag \
  --max-chars $MaxChars \
  --max-entries $MaxEntries \
  $stdlibFlag \
  --timeout $TimeoutSeconds
"@
        $res = Invoke-ContainerBashCapture $ContainerName $qCmd
        foreach ($l in $res.Lines) { Write-Output $l }
        exit $res.Code
    }

    "goals" {
        Ensure-ContainerRunning $ContainerName
        if ([string]::IsNullOrWhiteSpace($File)) {
            Fail "Action 'goals' requires -File <File.v>."
        }
        if ($Line -le 0) {
            Fail "Action 'goals' requires -Line <positive integer>."
        }
        Sync-DomainFiles $DomainName $ContainerName
        Sync-QueryHelper $ContainerName

        $baseFile = [System.IO.Path]::GetFileName($File)
        if (-not $baseFile.EndsWith(".v")) {
            $baseFile = "$baseFile.v"
        }
        $tacticB64 = [Convert]::ToBase64String([System.Text.Encoding]::UTF8.GetBytes($Tactic))
        $gCmd = @"
set -euo pipefail
TAC_STR="`$(printf '%s' '$tacticB64' | base64 -d)"
if [ -n "`$TAC_STR" ]; then
  timeout --kill-after=5 $TimeoutSeconds python3 /tmp/rocq-dev/_rocq_query.py goals \
    --workspace /tmp/rocq-dev \
    --file "$DomainName/$baseFile" \
    --line $Line \
    --tactic "`$TAC_STR" \
    --probe-timeout $ProbeTimeoutSeconds \
    --timeout $TimeoutSeconds
else
  timeout --kill-after=5 $TimeoutSeconds python3 /tmp/rocq-dev/_rocq_query.py goals \
    --workspace /tmp/rocq-dev \
    --file "$DomainName/$baseFile" \
    --line $Line \
    --timeout $TimeoutSeconds
fi
"@
        $res = Invoke-ContainerBashCapture $ContainerName $gCmd
        foreach ($l in $res.Lines) { Write-Output $l }
        exit $res.Code
    }

    "sync" {
        Ensure-ContainerRunning $ContainerName
        Sync-DomainFiles $DomainName $ContainerName
        Write-Output "Synced $DomainName/rocq -> ${ContainerName}:/tmp/rocq-dev/$DomainName."
        exit 0
    }

    "check" {
        Ensure-ContainerRunning $ContainerName
        Sync-DomainFiles $DomainName $ContainerName

        $voTargets = New-Object System.Collections.Generic.List[string]
        if ($Targets.Count -eq 0) {
            $domSrc = Join-Path $RepoRoot "$DomainName\rocq"
            Get-ChildItem -LiteralPath $domSrc -Filter "*.v" -File | Where-Object { $_.Name -ne "Extract.v" } | Sort-Object Name | ForEach-Object {
                $voTargets.Add("$DomainName/$($_.Name -replace '\.v$', '.vo')")
            }
        }
        else {
            foreach ($t in $Targets) {
                $base = [System.IO.Path]::GetFileName($t)
                if ($base.EndsWith(".v")) {
                    $base = $base.Substring(0, $base.Length - 2) + ".vo"
                }
                elseif (-not $base.EndsWith(".vo")) {
                    $base = "$base.vo"
                }
                $voTargets.Add("$DomainName/$base")
            }
        }

        if ($voTargets.Count -eq 0) {
            Fail "No .v targets found to check in '$DomainName/rocq'."
        }

        $sw = [System.Diagnostics.Stopwatch]::StartNew()
        $targetStr = ($voTargets -join " ")
        $checkCmd = @"
set -euo pipefail
cd /tmp/rocq-dev
timeout --kill-after=10 $TimeoutSeconds dune build $targetStr > /tmp/rocq-dev/last_check.log 2>&1
"@
        $rc = Invoke-ContainerBash $ContainerName $checkCmd
        $sw.Stop()
        $secs = [math]::Round($sw.Elapsed.TotalSeconds, 1)

        if ($rc -eq 0) {
            Write-Output "OK: $targetStr (${secs}s)"
            exit 0
        }
        elseif ($rc -eq 124 -or $rc -eq 137) {
            Write-Output "TIMEOUT (${TimeoutSeconds}s): $targetStr (${secs}s) -- possible runaway tactic/reduction loop in rocqworker"
            $logLines = @(docker exec $ContainerName cat /tmp/rocq-dev/last_check.log)
            Print-CappedLog $logLines $MaxLines $ContainerName
            exit $rc
        }
        else {
            Write-Output "FAIL: $targetStr (${secs}s)"
            $logLines = @(docker exec $ContainerName cat /tmp/rocq-dev/last_check.log)
            Print-CappedLog $logLines $MaxLines $ContainerName
            exit $rc
        }
    }
}
