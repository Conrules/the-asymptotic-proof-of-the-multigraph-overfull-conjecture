[CmdletBinding()]
param(
    [Parameter(Mandatory, Position = 0)]
    [string] $Module,
    [string] $Packages,
    [string] $BuildLibrary,
    [string[]] $AdditionalLibraries = @()
)

$ErrorActionPreference = 'Stop'
if (!$Packages) {
    $Packages = Join-Path $PSScriptRoot '.lake/packages'
}
$Packages = (Resolve-Path -LiteralPath $Packages).Path
$modulePart = $Module.Replace('.', '/')
if ($modulePart -notmatch '^[A-Za-z0-9_-]+(/[A-Za-z0-9_-]+)*$') {
    throw "Expected a Lean module name, got $Module"
}
$source = Join-Path $PSScriptRoot "$modulePart.lean"
if (!$BuildLibrary) { $BuildLibrary = Join-Path $PSScriptRoot '.lake/build/lib/lean' }
$localLib = [IO.Path]::GetFullPath($BuildLibrary)
$mathlibObject = Join-Path $Packages 'mathlib/.lake/build/lib/lean/Mathlib.olean'
if (!(Test-Path -LiteralPath $mathlibObject -PathType Leaf)) {
    throw "Mathlib cache unavailable at $mathlibObject"
}
$libraries = @(Get-ChildItem -LiteralPath $Packages -Directory | ForEach-Object {
    $lib = Join-Path $_.FullName '.lake/build/lib/lean'
    if (Test-Path -LiteralPath $lib -PathType Container) { $lib }
})
$ole = Join-Path $localLib "$modulePart.olean"
New-Item -ItemType Directory -Path (Split-Path -Parent $ole) -Force | Out-Null
$previous = $env:LEAN_PATH
$external = @($AdditionalLibraries | ForEach-Object { (Resolve-Path -LiteralPath $_).Path })
$env:LEAN_PATH = (@($localLib) + $external + $libraries) -join [IO.Path]::PathSeparator
Push-Location -LiteralPath $PSScriptRoot
try {
    & elan run leanprover/lean4:v4.33.1 lean -DwarningAsError=true -o $ole --root=$PSScriptRoot $source
    $code = $LASTEXITCODE
} finally {
    Pop-Location
    $env:LEAN_PATH = $previous
}
exit $code
