param([string]$Weights = (Join-Path $PSScriptRoot 'paths.json'), [switch]$Control)
$ErrorActionPreference = 'Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'Plateau.cs') -CompilerOptions '/optimize'
$results = [Plateau]::Run($Weights, $Control.IsPresent)
$results
if (-not $Control -and (($results | ConvertFrom-Json) | Where-Object { $_.survived -ne 0 })) {
    throw 'A balanced word survived the cap conditions.'
}
