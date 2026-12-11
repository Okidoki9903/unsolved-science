param(
    [int]$Leaf = 1,
    [int]$Cap = 13,
    [string]$Paths = (Join-Path $PSScriptRoot 'paths.json'),
    [long]$MaxPaths = 0,
    [int]$MaxSeconds = 600,
    [switch]$Controls
)
$ErrorActionPreference = 'Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'BudgetParity.cs'), (Join-Path $PSScriptRoot 'PlantedControls.cs') -CompilerOptions '/optimize', '/checked', '/warnaserror'
if ($Controls) {
    [BudgetParity]::Controls()
    [BudgetParity]::PlantedControls()
} else {
    [BudgetParity]::Run((Resolve-Path -LiteralPath $Paths).Path, $Leaf, $Cap, $MaxPaths, $MaxSeconds)
}
