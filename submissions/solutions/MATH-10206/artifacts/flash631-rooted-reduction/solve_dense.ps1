$ErrorActionPreference = 'Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'Dense.cs') -CompilerOptions '/optimize'
[RootedGame]::Dense()
