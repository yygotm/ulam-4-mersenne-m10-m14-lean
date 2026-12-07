#requires -Version 7.0
param([Parameter(Mandatory)][string]$Archive)

$ErrorActionPreference = 'Stop'
$uri = '{0}/{1}/{2}' -f 'https://github.com/leanprover', 'lean4', 'releases/download/v4.36.0/lean-4.36.0-linux.tar.zst'
$expected = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
$target = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Archive)
$file = [IO.File]::Open($target, [IO.FileMode]::CreateNew, [IO.FileAccess]::Write, [IO.FileShare]::None)
$client = [Net.Http.HttpClient]::new()
try {
    $stream = $client.GetStreamAsync($uri).GetAwaiter().GetResult()
    try {
        $stream.CopyTo($file)
    } finally {
        $stream.Dispose()
    }
} finally {
    $file.Dispose()
    $client.Dispose()
}
$actual = (Get-FileHash -Algorithm SHA256 -LiteralPath $target).Hash.ToLowerInvariant()
if ($actual -ne $expected) {
    throw "Lean archive SHA-256 mismatch. Expected $expected, got $actual."
}
Write-Output "Lean 4.36.0 archive SHA-256 $actual verified"
