#requires -Version 7.0
param(
    [Parameter(Mandatory)]
    [ValidateSet(10, 11, 12, 13, 14)][int]$Exponent,
    [Parameter(Mandatory)]
    [string]$Archive,
    [ValidateSet('all', 'proof', 'negative')][string]$Stage = 'all',
    [Parameter(Mandatory)]
    [ValidatePattern('^[A-Za-z0-9][A-Za-z0-9-]{0,31}$')][string]$RunTag
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
if ($Exponent -eq 13 -and $Stage -eq 'all') {
    throw 'Run exponent 13 as separate proof and negative stages.'
}
if ($Exponent -ne 13 -and $Stage -ne 'all') {
    throw 'Use all for exponents 10, 11, 12 and 14.'
}

$root = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..')).Path
$archivePath = (Resolve-Path -LiteralPath $Archive).Path
$image = 'gcc@sha256:9188ac751ca24431dc43dbd142a223c98ea74f01d2858e84d30ba342a0d67844'
$memory = if ($Exponent -eq 14) { '24g' } else { '8g' }
$suffix = if ($Stage -eq 'all') { '' } else { "-$Stage" }
$log = Join-Path $root "records/$RunTag-m$Exponent$suffix.log"
$argsForDocker = @(
    'run', '--rm', '--pull', 'never', '--platform', 'linux/amd64',
    '--network', 'none', '--memory', $memory, '--memory-swap', $memory, '--cpus', '4',
    '--mount', "type=bind,source=$root,target=/src,readonly",
    '--mount', "type=bind,source=$archivePath,target=/lean-release.tar.zst,readonly"
)
if ($Exponent -eq 14) {
    $argsForDocker += @('--name', 'ulam-lean14-24g')
}
$argsForDocker += @($image, 'bash', '/src/scripts/offline.sh', "$Exponent", $Stage)

try {
    $file = [IO.File]::Open($log, [IO.FileMode]::CreateNew, [IO.FileAccess]::Write, [IO.FileShare]::Read)
} catch [IO.IOException] {
    if ([IO.File]::Exists($log)) { throw "Run tag already used for this case and stage. Choose a fresh -RunTag." }
    throw
}
try {
    $writer = [IO.StreamWriter]::new($file, [Text.UTF8Encoding]::new($false))
    try {
        $writer.NewLine = [string][char]10
        $writer.AutoFlush = $true
        $writer.WriteLine("HOST image=$image platform=linux/amd64 memory=$memory swap_limit=$memory network=none cpus=4")
        docker @argsForDocker 2>&1 | ForEach-Object {
            $line = $_.ToString()
            $writer.WriteLine($line)
            Write-Output $line
        }
        $status = $LASTEXITCODE
        $writer.WriteLine("HOST docker_exit=$status")
    } finally {
        $writer.Dispose()
    }
} finally {
    $file.Dispose()
}
exit $status
