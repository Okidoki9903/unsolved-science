param(
    [string]$InputFile,
    [int]$Prefix = 16,
    [long]$NodeLimit = 0,
    [switch]$Controls
)
$ErrorActionPreference = 'Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'Replay.cs') -CompilerOptions '/checked', '/optimize', '/warnaserror'
if ($Controls) {
    [SphereReplay]::Controls()
} else {
    if (-not $InputFile) {
        $InputFile = Join-Path $PSScriptRoot '..\row-0.json'
        if (-not (Test-Path -LiteralPath $InputFile)) {
            $InputFile = Join-Path $PSScriptRoot '..\verified\sphere.json'
        }
    }
    [SphereReplay]::Run((Resolve-Path -LiteralPath $InputFile).Path, $Prefix, $NodeLimit)
}
