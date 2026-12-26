# Installs organum and what it needs on Windows: Git, Lean and uv, each only if it is missing. Nothing here needs an administrator.
#   powershell -ExecutionPolicy ByPass -c "irm https://raw.githubusercontent.com/organum-lean/organum-tool/main/install.ps1 | iex"
# To install another version, set $env:ORGANUM_VERSION to a branch, tag or commit first.
& {
    $ErrorActionPreference = "Stop"
    [Net.ServicePointManager]::SecurityProtocol = [Net.SecurityProtocolType]::Tls12
    $version = if ($env:ORGANUM_VERSION) { $env:ORGANUM_VERSION } else { "main" }
    function Find-Again { $env:Path = (@("$HOME\.elan\bin", "$HOME\.local\bin", $env:Path, [Environment]::GetEnvironmentVariable("Path", "User"), [Environment]::GetEnvironmentVariable("Path", "Machine")) | Where-Object { $_ }) -join ";" }
    function Test-Command($name) { [bool](Get-Command $name -ErrorAction SilentlyContinue) }
    Find-Again

    if (-not (Test-Command git)) {
        if (-not (Test-Command winget)) { throw "Install Git first, from https://git-scm.com/downloads, then run this again." }
        Write-Host "Installing Git ..."
        winget install --id Git.Git -e --source winget --accept-package-agreements --accept-source-agreements
        Find-Again
        if (-not (Test-Command git)) { throw "Git was installed, but this terminal can't see it yet. Open a new terminal and run this again." }
    }
    if (-not (Test-Command lake)) {
        Write-Host "Installing Lean ..."
        $elan = Join-Path $env:TEMP "elan-init.ps1"
        Invoke-WebRequest -UseBasicParsing "https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1" -OutFile $elan
        powershell -NoProfile -ExecutionPolicy ByPass -Command "& '$elan' -NoPrompt 1 -DefaultToolchain none"
        Remove-Item $elan
        Find-Again
        if (-not (Test-Command lake)) { throw "Lean could not be installed. See https://lean-lang.org/install/, then run this again." }
    }
    if (-not (Test-Command uv)) {
        Write-Host "Installing uv, which brings its own Python ..."
        powershell -NoProfile -ExecutionPolicy ByPass -Command "irm https://astral.sh/uv/install.ps1 | iex"
        Find-Again
        if (-not (Test-Command uv)) { throw "uv could not be installed. See https://docs.astral.sh/uv/getting-started/installation/, then run this again." }
    }
    Write-Host "Installing organum ..."
    uv tool install --force --python 3.13 "git+https://github.com/organum-lean/organum-tool@$version"
    if ($LASTEXITCODE) { throw "organum could not be installed. What uv says is above." }
    uv tool update-shell
    Write-Host "`nReady. Open a new terminal, go to the folder where you keep your work, and run:`n`n  organum new Ponds --called `"Your name`"`n"
}
