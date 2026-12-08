[CmdletBinding()]
param(
    [string] $Packages,
    [string] $BuildLibrary,
    [string] $GoldbergArtifacts,
    [string] $CFSArtifacts,
    [switch] $CFSRegular,
    [switch] $BoundarySteps,
    [switch] $PaletteSteps
)

$ErrorActionPreference = 'Stop'
if ($CFSRegular -and (!$CFSArtifacts -or !$GoldbergArtifacts)) {
    throw '-CFSRegular requires both -CFSArtifacts and -GoldbergArtifacts'
}
if ($BoundarySteps -and !$CFSArtifacts) {
    throw '-BoundarySteps requires -CFSArtifacts'
}
if ($PaletteSteps -and !$CFSArtifacts) {
    throw '-PaletteSteps requires -CFSArtifacts'
}
$verified = [System.Collections.Generic.HashSet[string]]::new()
$visiting = [System.Collections.Generic.HashSet[string]]::new()

function Verify-Module([string] $Module) {
    if ($verified.Contains($Module)) { return }
    if (!$visiting.Add($Module)) { throw "Circular project imports at $Module" }
    $source = Join-Path $PSScriptRoot ($Module.Replace('.', '/') + '.lean')
    foreach ($line in Get-Content -LiteralPath $source -Encoding utf8) {
        if ($line -match '^import\s+(StiebitzOverfull(?:\.[A-Za-z_0-9]+)*)\s*$') {
            Verify-Module $Matches[1]
        }
    }
    Write-Host "Checking $Module"
    & (Join-Path $PSScriptRoot 'LeanLocal.ps1') $Module -Packages $Packages -BuildLibrary $BuildLibrary
    if ($LASTEXITCODE -ne 0) { throw "Lean rejected $Module" }
    [void] $visiting.Remove($Module)
    [void] $verified.Add($Module)
}

Verify-Module Audit
Write-Host "Verified $($verified.Count) Lean modules."

if ($GoldbergArtifacts) {
    foreach ($module in 'Upstream.GoldbergSeymourBridge', 'Upstream.GoldbergSeymourProof') {
        Write-Host "Checking $module"
        & (Join-Path $PSScriptRoot 'LeanLocal.ps1') $module -Packages $Packages -BuildLibrary $BuildLibrary `
            -AdditionalLibraries $GoldbergArtifacts
        if ($LASTEXITCODE -ne 0) { throw "Lean rejected $module" }
    }
}

if ($CFSArtifacts) {
    foreach ($module in 'Upstream.CFSMultigraphBridge', 'Upstream.CFSEdmondsBridge', 'Upstream.CFSEdmondsProof') {
        Write-Host "Checking $module"
        & (Join-Path $PSScriptRoot 'LeanLocal.ps1') $module -Packages $Packages -BuildLibrary $BuildLibrary `
            -AdditionalLibraries $CFSArtifacts
        if ($LASTEXITCODE -ne 0) { throw "Lean rejected $module" }
    }
}

if ($CFSRegular) {
    foreach ($module in 'Upstream.BalanceBridge', 'Upstream.CFSPaletteProof', 'Upstream.SeedPaletteProof', `
        'Upstream.OutsideExtensionProof', 'Upstream.CFSRegularProof', 'Upstream.ManuscriptProof') {
        Write-Host "Checking $module"
        & (Join-Path $PSScriptRoot 'LeanLocal.ps1') $module -Packages $Packages -BuildLibrary $BuildLibrary `
            -AdditionalLibraries @($GoldbergArtifacts, $CFSArtifacts)
        if ($LASTEXITCODE -ne 0) { throw "Lean rejected $module" }
    }
}

if ($BoundarySteps) {
    foreach ($module in 'Upstream.BoundaryLinkReturn', 'Upstream.BoundarySwitchProof', `
        'Upstream.BoundaryDetachDegreeSum', 'Upstream.BoundaryInitialParityBridge', `
        'Upstream.BoundaryInitialInsertion', 'Upstream.BoundaryCircuitBridge', 'Upstream.BoundaryCircuitRepair', `
        'Upstream.BoundaryCircuitColouring', 'Upstream.BoundaryAmbientDonor', `
        'Upstream.BoundaryReturnEdges', 'Upstream.BoundaryFinalStages', `
        'Upstream.BoundaryCombinedLabels', 'Upstream.BoundaryAssignedCutTransfer', `
        'Upstream.BoundaryOddPairPaths', 'Upstream.BoundarySelectedPairs', 'Upstream.BoundaryLeafReserve', `
        'Upstream.BoundaryAuxiliaryInventory', 'Upstream.BoundaryAuxiliaryRecolour', `
        'Upstream.BoundaryAuxiliarySurgery', 'Upstream.BoundaryCoreCrossing', `
        'Upstream.BoundaryFinishCrossing', 'Upstream.BoundaryAmbientFinish', `
        'Upstream.BoundaryInitialPhysical', 'Upstream.BoundaryReturnInventory', `
        'Upstream.BoundaryBasicLeaf', 'Upstream.BoundaryBasicProof', `
        'Upstream.BoundaryAmbientSlackTransfer', 'Upstream.BoundaryAmbientDonorData', `
        'Upstream.BoundaryRepresentedLabels', 'Upstream.BoundaryAmbientAssembly', `
        'Upstream.BoundaryAmbientProof') {
        Write-Host "Checking $module"
        & (Join-Path $PSScriptRoot 'LeanLocal.ps1') $module -Packages $Packages -BuildLibrary $BuildLibrary `
            -AdditionalLibraries $CFSArtifacts
        if ($LASTEXITCODE -ne 0) { throw "Lean rejected $module" }
    }
}

if ($BoundarySteps -and $CFSRegular) {
    $module = 'Upstream.ManuscriptBoundaryProof'
    Write-Host "Checking $module"
    & (Join-Path $PSScriptRoot 'LeanLocal.ps1') $module -Packages $Packages -BuildLibrary $BuildLibrary `
        -AdditionalLibraries @($GoldbergArtifacts, $CFSArtifacts)
    if ($LASTEXITCODE -ne 0) { throw "Lean rejected $module" }
}

if ($PaletteSteps) {
    if (!$CFSRegular) {
        $module = 'Upstream.CFSPaletteProof'
        Write-Host "Checking $module"
        & (Join-Path $PSScriptRoot 'LeanLocal.ps1') $module -Packages $Packages -BuildLibrary $BuildLibrary `
            -AdditionalLibraries $CFSArtifacts
        if ($LASTEXITCODE -ne 0) { throw "Lean rejected $module" }
    }
    foreach ($module in 'Upstream.CFSSimplePaletteProof', 'Upstream.PalettePathConcentration', `
        'Upstream.PaletteLayerSelection', 'Upstream.PaletteFixedRandom', 'Upstream.PaletteFixedGraph', `
        'Upstream.PaletteFixedManuscript', 'Upstream.ManuscriptPaletteProof') {
        Write-Host "Checking $module"
        & (Join-Path $PSScriptRoot 'LeanLocal.ps1') $module -Packages $Packages -BuildLibrary $BuildLibrary `
            -AdditionalLibraries $CFSArtifacts
        if ($LASTEXITCODE -ne 0) { throw "Lean rejected $module" }
    }
}

if ($PaletteSteps -and $BoundarySteps -and $CFSRegular) {
    $module = 'Upstream.ManuscriptFullProof'
    Write-Host "Checking $module"
    & (Join-Path $PSScriptRoot 'LeanLocal.ps1') $module -Packages $Packages -BuildLibrary $BuildLibrary `
        -AdditionalLibraries @($GoldbergArtifacts, $CFSArtifacts)
    if ($LASTEXITCODE -ne 0) { throw "Lean rejected $module" }
}
