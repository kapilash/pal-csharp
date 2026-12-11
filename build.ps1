#requires -Version 7.0
<#
.SYNOPSIS
Builds pal-csharp and verifies its Pulse support library without Make.
.EXAMPLE
.\build.ps1
.EXAMPLE
.\build.ps1 -Configuration Release -SkipPulse
.EXAMPLE
.\build.ps1 -FStarVersion 2026-12-10 -FStarHome C:\tools\fstar
#>
[CmdletBinding()]
param(
    [ValidateSet('Debug', 'Release')]
    [string] $Configuration = 'Debug',

    [ValidatePattern('^\d{4}-\d{2}-\d{2}$')]
    [string] $FStarVersion = '2026-12-10',

    [string] $FStarHome = (Join-Path $PSScriptRoot 'tools\fstar'),

    [switch] $SkipPulse
)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'

function Invoke-Native {
    param([string] $Command, [string[]] $Arguments)

    & $Command @Arguments
    if ($LASTEXITCODE -ne 0) {
        throw "'$Command $($Arguments -join ' ')' failed with exit code $LASTEXITCODE."
    }
}

function Get-FStar {
    $ProgressPreference = 'SilentlyContinue'
    $version = [datetime]::ParseExact($FStarVersion, 'yyyy-MM-dd', [cultureinfo]::InvariantCulture)
    if ($version -lt [datetime]'2026-12-10') {
        throw 'pal-csharp requires F* nightly 2026-12-10 or newer on Windows.'
    }

    $homePath = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($FStarHome)
    $exe = Join-Path $homePath 'bin\fstar.exe'
    if (-not (Test-Path -LiteralPath $exe -PathType Leaf)) {
        if (Test-Path -LiteralPath $homePath) {
            throw "Incomplete F* installation at '$homePath'. Choose another -FStarHome or remove it before retrying."
        }
        if ($env:PROCESSOR_ARCHITECTURE -ne 'AMD64' -and $env:PROCESSOR_ARCHITEW6432 -ne 'AMD64') {
            throw 'Automatic F* installation requires x64 Windows. Supply a compatible installation with -FStarHome.'
        }
        Get-Command tar.exe -ErrorAction Stop | Out-Null

        $parent = Split-Path -Parent $homePath
        New-Item -ItemType Directory -Force -Path $parent | Out-Null
        $work = Join-Path $parent (".pal-fstar-" + [guid]::NewGuid().ToString('N'))
        New-Item -ItemType Directory -Path $work | Out-Null
        try {
            $archive = Join-Path $work 'fstar.zip'
            $url = "https://github.com/FStarLang/FStar-nightly/releases/download/nightly-$FStarVersion/fstar-Windows_NT-x86_64.zip"
            Write-Host "Downloading F* nightly-$FStarVersion..."
            Invoke-WebRequest -Uri $url -OutFile $archive -UseBasicParsing
            Unblock-File -LiteralPath $archive
            Invoke-Native -Command tar.exe -Arguments @('-xf', $archive, '-C', $work)
            $extracted = Join-Path $work 'fstar'
            if (-not (Test-Path -LiteralPath (Join-Path $extracted 'bin\fstar.exe') -PathType Leaf)) {
                throw 'The downloaded archive does not contain fstar\bin\fstar.exe.'
            }
            Move-Item -LiteralPath $extracted -Destination $homePath
        }
        finally {
            Remove-Item -LiteralPath $work -Recurse -Force
        }
    }

    $actual = @(Invoke-Native -Command $exe -Arguments @('--version'))
    if ($actual.Count -eq 0 -or $actual[0].Trim() -ne "F* nightly-$FStarVersion") {
        throw "Expected F* nightly-$FStarVersion at '$exe', got '$($actual -join '; ')'. Select the matching -FStarVersion or another -FStarHome."
    }
    Write-Host $actual[0]
    return $exe
}

function Get-PulseOrder {
    param([string[]] $DependencyOutput, [string[]] $Sources)

    $dependencies = @{}
    foreach ($source in $Sources) {
        $dependencies[$source] = [Collections.Generic.List[string]]::new()
    }
    $targets = [Collections.Generic.HashSet[string]]::new([StringComparer]::OrdinalIgnoreCase)
    $current = $null
    foreach ($line in $DependencyOutput) {
        if ($line -match '^_cache[\\/](?<file>[^\\/:\s]+\.fsti?)\.checked:') {
            $current = $Matches.file
            if (-not $dependencies.ContainsKey($current)) {
                throw "Unexpected local dependency target '$current'."
            }
            $targets.Add($current) | Out-Null
        }
        elseif ($line -match '^\s+' -and $null -ne $current) {
            foreach ($match in [regex]::Matches($line, '(?:^|\s)_cache[\\/]([^\\/\s]+\.fsti?)\.checked')) {
                $dependencies[$current].Add($match.Groups[1].Value)
            }
        }
        else {
            $current = $null
        }
    }
    foreach ($source in $Sources) {
        if (-not $targets.Contains($source)) {
            throw "F* did not emit a dependency rule for '$source'."
        }
    }

    $state = @{}
    $ordered = [Collections.Generic.List[string]]::new()
    function Visit-PulseModule {
        param([string] $Source)

        if ($state[$Source] -eq 'done') { return }
        if ($state[$Source] -eq 'visiting') { throw "Cyclic Pulse dependency at '$Source'." }
        if (-not $dependencies.ContainsKey($Source)) { throw "Missing Pulse source '$Source'." }
        $state[$Source] = 'visiting'
        foreach ($dependency in $dependencies[$Source]) {
            Visit-PulseModule $dependency
        }
        $state[$Source] = 'done'
        $ordered.Add($Source)
    }
    foreach ($source in $Sources) {
        Visit-PulseModule $source
    }
    return $ordered.ToArray()
}

Get-Command dotnet -ErrorAction Stop | Out-Null
Push-Location $PSScriptRoot
try {
    Invoke-Native -Command dotnet -Arguments @('build', 'Pal.slnx', '--configuration', $Configuration, '--nologo')
    if (-not $SkipPulse) {
        $fstar = Get-FStar
        Push-Location (Join-Path $PSScriptRoot 'pulse')
        try {
            New-Item -ItemType Directory -Force -Path _cache | Out-Null
            $options = @(
                '--cache_checked_modules', '--cache_dir', '_cache',
                '--already_cached', 'Prims,FStar,Pulse.Nolib,Pulse.Class,Pulse.Lib,PulseCore',
                '--include', '_cache', '--include', '.'
            )
            $sources = @(Get-ChildItem -File | Where-Object { $_.Extension -in '.fst', '.fsti' } |
                Sort-Object Name | Select-Object -ExpandProperty Name)
            $deps = @(Invoke-Native -Command $fstar -Arguments ($options + @('--dep', 'full') + $sources))
            $ordered = @(Get-PulseOrder -DependencyOutput $deps -Sources $sources)
            foreach ($source in $ordered) {
                Write-Host "Verifying $source"
                Invoke-Native -Command $fstar -Arguments ($options + @($source))
            }
        }
        finally {
            Pop-Location
        }
    }
    Write-Host 'Build succeeded.'
}
finally {
    Pop-Location
}
