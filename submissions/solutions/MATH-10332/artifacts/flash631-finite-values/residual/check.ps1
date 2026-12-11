param(
    [string]$InputFile,
    [ValidateSet(34,63)][int]$Order = 63,
    [int]$Prefix = -1,
    [switch]$Controls
)
$ErrorActionPreference = 'Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'Sphere.cs') -CompilerOptions '/optimize'
if ($Controls) {
    foreach ($case in (Get-Content -LiteralPath $InputFile -Raw | ConvertFrom-Json)) {
        [Sphere]::Run($case.file, $case.prefix, [long]::MaxValue, $true)
    }
} else {
    if ($Prefix -eq -1) { $Prefix = if ($Order -eq 63) { 16 } else { 10 } }
    $rows = if ($InputFile) { Get-Item -LiteralPath $InputFile } else {
        Get-ChildItem -Path (Join-Path $PSScriptRoot "order$Order/row-*.json") | Sort-Object Name
    }
    if (@($rows).Count -eq 0) { throw 'No search rows found.' }
    foreach ($row in $rows) {
        $result = [Sphere]::Run($row.FullName, $Prefix, [long]::MaxValue, $false)
        $result
        $parsed = $result | ConvertFrom-Json
        if (-not $parsed.complete -or $parsed.hits.Count -ne 0) {
            throw 'The reduction did not exhaust the input with zero survivors.'
        }
    }
}
