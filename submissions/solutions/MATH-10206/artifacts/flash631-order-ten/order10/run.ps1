param(
    [switch]$Full,
    [ValidateRange(1, 12005168)][int]$SampleSize = 12000,
    [int]$Seed = 1020610,
    [ValidateRange(1, 12005168)][int]$CheckpointSize = 250000,
    [ValidatePattern('^[a-z0-9_-]+$')][string]$PilotTag = 'pilot',
    [ValidatePattern('^[a-z0-9_-]+$')][string]$Tag = ''
)

$ErrorActionPreference = 'Stop'
$inputPath = Join-Path $PSScriptRoot 'graph10.g6.gz'
$sourcePath = Join-Path $PSScriptRoot 'OrderTen.cs'
if ((Get-Item -LiteralPath $inputPath).Length -ne 31112164) { throw 'Unexpected graph10 gzip size' }
$sourceDigest = (Get-FileHash -Algorithm SHA256 -LiteralPath $sourcePath).Hash.ToLowerInvariant()
if ($Tag -eq '') { $Tag = if ($Full) { 'full' } else { 'pilot' } }
$reportPath = Join-Path $PSScriptRoot "$Tag.json"
$journalPath = Join-Path $PSScriptRoot "$Tag.checkpoints.jsonl"
if ((Test-Path -LiteralPath $reportPath) -or (Test-Path -LiteralPath $journalPath)) { throw 'Run tag already in use' }

$expectedInput = ''
$conservativeSeconds = $null
$count = $SampleSize
if ($Full) {
    $pilot = Get-Content -LiteralPath (Join-Path $PSScriptRoot "$PilotTag.json") -Raw | ConvertFrom-Json
    if ($pilot.source_sha256 -ne $sourceDigest -or $pilot.result.Mode -ne 'PILOT') { throw 'Current source lacks pilot' }
    $conservativeSeconds = 3 * $pilot.result.ProjectedSecondsIncludingScan
    if ($conservativeSeconds -ge 18000) { throw "Conservative one-thread forecast $conservativeSeconds s exceeds workstation threshold" }
    $expectedInput = $pilot.result.InputSha256
    $count = 0
}

Add-Type -Path $sourcePath -CompilerOptions '/optimize'
$result = [OrderTen]::Run($inputPath, $journalPath, $count, $Seed, $CheckpointSize, $expectedInput)
$record = [ordered]@{
    scope = 'All order-ten Alice openings at palette three. Compute palette four at all three-color winning openings, and at all vertices on any graph with a designated reversal. Empty-board comparison is only palette three to four.'
    source_sha256 = $sourceDigest
    runner_sha256 = (Get-FileHash -Algorithm SHA256 -LiteralPath $PSCommandPath).Hash.ToLowerInvariant()
    dotnet = [System.Runtime.InteropServices.RuntimeInformation]::FrameworkDescription
    conservative_forecast_seconds = $conservativeSeconds
    result = $result
}
$record | ConvertTo-Json -Depth 9 | Set-Content -LiteralPath $reportPath -Encoding utf8
Write-Host "mode=$($result.Mode) graphs=$($result.Counts.Graphs) CPU=$($result.CpuSeconds)s wall=$($result.WallSeconds)s optimized=$($result.OptimizedSeconds)s baseline=$($result.BaselineSeconds)s forecast=$($result.ProjectedSecondsIncludingScan)s reversals=$($result.Counts.DesignatedReversalGraphs)"
