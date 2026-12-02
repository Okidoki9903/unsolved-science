param(
    [switch]$Full,
    [ValidateRange(1, 12005168)][int]$SampleSize = 8000,
    [int]$Seed = 1020645,
    [ValidateRange(1, 12005168)][int]$CheckpointSize = 100000,
    [ValidateSet('ALL','UPPER','LOWER')][string]$Strategy = 'ALL',
    [switch]$Marking,
    [ValidatePattern('^[a-z0-9_-]+$')][string]$PilotTag = 'empty-pilot',
    [ValidatePattern('^[a-z0-9_-]+$')][string]$Tag = ''
)

$ErrorActionPreference = 'Stop'
$Strategy = $Strategy.ToUpperInvariant()
$inputPath = Join-Path $PSScriptRoot 'graph10.g6.gz'
$sourcePath = Join-Path $PSScriptRoot 'EmptyTen.cs'
if ((Get-Item -LiteralPath $inputPath).Length -ne 31112164) { throw 'Unexpected graph10 gzip size' }
$sourceDigest = (Get-FileHash -Algorithm SHA256 -LiteralPath $sourcePath).Hash.ToLowerInvariant()
$designated = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'full.json') -Raw | ConvertFrom-Json
if ($designated.result.Mode -ne 'FULL' -or $designated.result.Counts.Graphs -ne 12005168) { throw 'Designated sweep is incomplete' }
if ($Tag -eq '') { $Tag = if ($Full) { 'empty-full' } else { 'empty-pilot' } }
$reportPath = Join-Path $PSScriptRoot "$Tag.json"
$journalPath = Join-Path $PSScriptRoot "$Tag.checkpoints.jsonl"
if ((Test-Path -LiteralPath $reportPath) -or (Test-Path -LiteralPath $journalPath)) { throw 'Run tag already in use' }

$count = $SampleSize
$conservativeSeconds = $null
if ($Full) {
    $pilot = Get-Content -LiteralPath (Join-Path $PSScriptRoot "$PilotTag.json") -Raw | ConvertFrom-Json
    if ($pilot.source_sha256 -ne $sourceDigest -or $pilot.result.Mode -ne 'PILOT' -or
        $pilot.result.Strategy -ne $Strategy -or $pilot.result.Marking -ne $Marking.IsPresent) { throw 'Current configuration lacks pilot' }
    $designatedPilot = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'pilot.json') -Raw | ConvertFrom-Json
    $conservativeSeconds = 3 * $pilot.result.ProjectedCpuSeconds + $pilot.result.CpuSeconds +
        $designated.result.CpuSeconds + $designatedPilot.result.CpuSeconds
    if ($conservativeSeconds -ge 18000) { throw "Conservative one-thread forecast $conservativeSeconds s exceeds workstation threshold" }
    $count = 0
}

Add-Type -Path $sourcePath -CompilerOptions '/optimize'
$result = [EmptyTen]::Run($inputPath, $journalPath, $designated.result.InputSha256, $count, $Seed, $CheckpointSize,
    $Strategy, $Marking.IsPresent)
$record = [ordered]@{
    scope = 'Alice-start empty-board implications 4 to 5 through 9 to 10. An unnecessary palette decision can be skipped when an implication already follows from a lower Bob win or an upper Alice win.'
    source_sha256 = $sourceDigest
    runner_sha256 = (Get-FileHash -Algorithm SHA256 -LiteralPath $PSCommandPath).Hash.ToLowerInvariant()
    designated_report_sha256 = (Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $PSScriptRoot 'full.json')).Hash.ToLowerInvariant()
    dotnet = [System.Runtime.InteropServices.RuntimeInformation]::FrameworkDescription
    conservative_combined_forecast_seconds = $conservativeSeconds
    result = $result
}
$record | ConvertTo-Json -Depth 9 | Set-Content -LiteralPath $reportPath -Encoding utf8
Write-Host "mode=$($result.Mode) graphs=$($result.Counts.Graphs) CPU=$($result.CpuSeconds)s wall=$($result.WallSeconds)s forecast=$($result.ProjectedCpuSeconds)s reversals=$($result.Counts.Reversals -join ',')"
