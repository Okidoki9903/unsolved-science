param(
    [switch]$Full,
    [ValidateRange(1, 12005168)][int]$Sample = 12000,
    [int]$Seed = 1020611,
    [ValidatePattern('^[a-z0-9_-]+$')][string]$Tag = ''
)

$ErrorActionPreference = 'Stop'
$base = Join-Path $PSScriptRoot '../order10'
$inputPath = Join-Path $base 'graph10.g6.gz'
$sourcePath = Join-Path $PSScriptRoot 'BobFirstTen.cs'
$expected = 'a16f47a95e3e174f4b08042fec95dce8b67712b0e465b5097ffd9334dde2faf8'
if ((Get-Item -LiteralPath $inputPath).Length -ne 31112164) { throw 'Unexpected compressed catalogue size' }
$sourceDigest = (Get-FileHash -Algorithm SHA256 -LiteralPath $sourcePath).Hash.ToLowerInvariant()
if ($Tag -eq '') { $Tag = if ($Full) { 'full' } else { 'pilot' } }
$reportPath = Join-Path $PSScriptRoot "$Tag.json"
$journalPath = Join-Path $PSScriptRoot "$Tag.checkpoints.jsonl"
if ((Test-Path -LiteralPath $reportPath) -or (Test-Path -LiteralPath $journalPath)) { throw 'Run tag already in use' }
$count = $Sample
if ($Full) {
    $pilot = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'pilot.json') -Raw | ConvertFrom-Json
    if ($pilot.source_sha256 -ne $sourceDigest -or $pilot.result.Mode -ne 'PILOT') { throw 'Current source lacks a pilot' }
    if (3 * $pilot.result.ProjectedCpuSeconds -ge 18000) { throw 'Conservative forecast crosses the local-compute limit' }
    $count = 0
}
Add-Type -Path $sourcePath -CompilerOptions '/optimize'
$result = [BobFirstTen]::Run($inputPath, $journalPath, $expected, $count, $Seed, 250000)
$record = [ordered]@{
    scope = 'Uncolored order-ten graphs with Bob starting. Solve k=3, then k=4 whenever Alice won at k=3. An isolated root precolored by Alice converts this into a legal one-opening position on eleven vertices.'
    source_sha256 = $sourceDigest
    runner_sha256 = (Get-FileHash -Algorithm SHA256 -LiteralPath $PSCommandPath).Hash.ToLowerInvariant()
    prior_kernel_sha256 = (Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $base 'OrderTen.cs')).Hash.ToLowerInvariant()
    data_source = 'https://users.cecs.anu.edu.au/~bdm/data/graph10.g6.gz'
    dotnet = [System.Runtime.InteropServices.RuntimeInformation]::FrameworkDescription
    result = $result
}
$record | ConvertTo-Json -Depth 8 | Set-Content -LiteralPath $reportPath -Encoding utf8
Write-Host "$($result.Mode): $($result.Counts.Graphs) graphs, $($result.Counts.BothAlice) A/A, $($result.Counts.Reversals) reversals, CPU $($result.CpuSeconds)s, forecast $($result.ProjectedCpuSeconds)s"
