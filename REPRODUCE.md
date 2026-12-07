# Reproducing the Lean audits

## Requirements and setup

Use PowerShell 7 and a Docker Engine running Linux containers with cgroup v2. The container platform is `linux/amd64`. The pinned image contains GCC, Python 3 and the system zstd library. The toolchain is the official Linux Lean 4.36.0 binary release for x86-64.

From the package root, set `$archive` to a path **outside this directory** and run the following setup. These are the two networked preparation steps.

```powershell
$archive = Join-Path ([IO.Path]::GetTempPath()) 'lean-4.36.0-linux.tar.zst'
pwsh -NoProfile -File ./scripts/fetch-lean.ps1 -Archive $archive
docker pull --platform linux/amd64 gcc@sha256:9188ac751ca24431dc43dbd142a223c98ea74f01d2858e84d30ba342a0d67844
```

Use a fresh path to download the archive, or reuse an existing copy if its SHA-256 matches the value below. The fetch script downloads from the official release URL and verifies this value. The offline script verifies it again inside every container before extraction. For a manual download, find `lean-4.36.0-linux.tar.zst` in the official release metadata and use its `browser_download_url`. [Lean 4.36.0 release notes](https://lean-lang.org/doc/reference/4.36.0/releases/v4.36.0/) · [GitHub release metadata](https://api.github.com/repositories/129571436/releases/tags/v4.36.0)

```text
2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  lean-4.36.0-linux.tar.zst
```

The GCC digest pins the OCI index. Its `linux/amd64` manifest is `sha256:5aaa12872cb0cb0249c7fa375cee20df710fea3836ebdc5fb826dba8c3251997`. The audit uses `--pull never` and `--network none`. The mount containing the package and the mount containing the archive are read-only. Lake receives a fresh, writable source copy under a container temporary directory. The dependency-free manifests use the same names as their Lake files. Every run uses 4 Docker CPUs and `LEAN_NUM_THREADS=2`.

From the package root, verify the distributed files before starting the audit. A POSIX shell with GNU coreutils can run `sha256sum -c MANIFEST.sha256`.

## Run the audits

For $m=10,11,12$, each command performs the complete audit in a separate 8 GiB container with swap disabled.

```powershell
pwsh -NoProfile -File ./scripts/reproduce.ps1 -Archive $archive -Exponent 10 -RunTag replay1
pwsh -NoProfile -File ./scripts/reproduce.ps1 -Archive $archive -Exponent 11 -RunTag replay1
pwsh -NoProfile -File ./scripts/reproduce.ps1 -Archive $archive -Exponent 12 -RunTag replay1
```

For $m=13$, run the proof and false membership claim in one 8 GiB container and the data corruption checks in a second 8 GiB container. Run the commands sequentially. Each stage has a 3,540-second measured timeout. The runner records a separate proof or data completion line for each stage.

```powershell
pwsh -NoProfile -File ./scripts/reproduce.ps1 -Archive $archive -Exponent 13 -Stage proof -RunTag replay1
pwsh -NoProfile -File ./scripts/reproduce.ps1 -Archive $archive -Exponent 13 -Stage negative -RunTag replay1
```

For $m=14$, the complete audit runs in one 24 GiB container, with swap disabled and a 14,390-second measured timeout. The runner uses a fixed container name to prevent overlapping $m=14$ runs through this command.

```powershell
pwsh -NoProfile -File ./scripts/reproduce.ps1 -Archive $archive -Exponent 14 -RunTag replay1
```

The runner writes `records/<run-tag>-m<exponent>.log`, with a stage suffix for $m=13$. It refuses an existing filename. For a rerun, use a fresh tag. An audit is complete when the expected audit line and zero statuses appear. For $m=13$, require both `PROOF AUDIT PASS` and `DATA AUDIT PASS` in their respective logs. For the other cases, require `AUDIT PASS`. The script records the Docker exit status in `HOST docker_exit` and returns that status.

## What the audit checks

- Each proof stage builds the case, prints the main theorem and its axioms, and type-checks a second declaration with the explicit numerical statement. It checks `four_present` and `not_three`. A false membership claim for $F+2$ must fail because its right-hand side is false.
- The data stages for $m=10$ through $13$ reject flipped bits in the seed row and the last nonseed row, and reject stopping either window one propagation round early. The $m=10$ audit also compares table membership with a direct Ulam computation for the small seed $v=15$ through 1852.
- For $m=14$, the flipped seed bit fails the seed-row equality. The flipped last nonseed bit fails the four-lag recurrence check. These controls are on the recurrence checker used in the finite base. The two one-round-short window failures are conjuncts of the two native window checks and give `left_one_fewer` and `right_one_fewer`. Kernel evaluation checks `Ulam.U 16383 4` and `¬ Ulam.U 16383 6`. The full fourth-term membership conclusion uses the native checks.
- In the separate Claude source audit, the kernel membership controls for `Ulam.U 1023 4` and `¬ Ulam.U 1023 6` and the supplementary corrupted prefix, near and middle checks covered only the $m=10$ configuration. Those supplementary programs are outside the replay commands here.

## Run records

The elapsed time for $m=10$ through $13$ starts after archive extraction. The $m=14$ timer includes extraction. Container peak memory includes file cache in both profiles. RSS is the recorded maximum for child processes in KiB. OOM counts are read from cgroup events. The historical runs below all report zero OOM events and zero measured exit statuses.

### Clean runs using this package

| Case | Package log | Elapsed (s) | cgroup peak (bytes) | Max RSS (KiB) | OOM |
|---:|---|---:|---:|---:|---:|
| 10 | [package-m10.log](records/package-m10.log) | 29.483 | 3,840,167,936 | 909,972 | 0 |
| 11 | [package-m11.log](records/package-m11.log) | 102.327 | 4,222,185,472 | 1,422,140 | 0 |
| 12 | [package-m12.log](records/package-m12.log) | 951.907 | 5,312,917,504 | 2,478,748 | 0 |
| 13 proof | [package-m13-proof.log](records/package-m13-proof.log) | 1753.677 | 8,589,934,592 | 7,629,096 | 0 |
| 13 data | [package-m13-negative.log](records/package-m13-negative.log) | 1202.098 | 8,116,461,568 | 4,567,984 | 0 |
| 14 | [package-m14.log](records/package-m14.log) | 7168.669 | 25,769,803,776 | 23,902,960 | 0 |

The initial package checks ran $m=10,11,12$. The packaged $m=13$ and $m=14$ profiles were not run at that stage. The last three rows record the clean replays on 7 December 2026 UTC (8 December 2026 in Japan) with the same build inputs and scripts. All six runs in the table record `HOST docker_exit=0`.

For $m=13$, the two measured stages total about **49 minutes** at **8 GiB**, plus two archive setups. The proof stage reached the container memory limit while peak process RSS was 7,629,096 KiB, about 0.78 GB below the limit. For $m=14$, the complete audit took about **two hours** at **24 GiB** and the container reached its memory limit. A different host or additional memory pressure can change timing and peak usage.

### GPT's original project runs

The $m=10$ through $12$ logs are from the original fixed audit procedure and use the original `gcc:14` tag. For $m=13$ the original audit uses separate proof and data containers with the same tag. The $m=14$ production audit uses the same image digest as this package.

| Case | Original log name and bundled copy | Elapsed (s) | cgroup peak (bytes) | Max RSS (KiB) |
|---|---|---:|---:|---:|
| 10 | [clean-r1-m10.log](records/gpt-m10.log) | 40.315 | 3,758,428,160 | 888,820 |
| 11 | [clean-r1-m11.log](records/gpt-m11.log) | 120.850 | 4,150,534,144 | 1,344,264 |
| 12 | [clean-r1-m12.log](records/gpt-m12.log) | 1105.225 | 5,241,221,120 | 2,415,328 |
| 13 proof | [clean-m13-proof.log](records/gpt-m13-proof.log) | 1791.261 | 8,589,934,592 | 7,583,880 |
| 13 data | [clean-m13-negative.log](records/gpt-m13-negative.log) | 1261.645 | 8,116,424,704 | 4,568,100 |
| 14 | [clean-14-wide-proof-r1.log](records/gpt-m14.log) | 7007.888 | 25,769,803,776 | 23,905,120 |

### Claude's reruns of the original scripts

Claude staged a clean source copy and reran the original build scripts for $m=10$, $m=11$ and $m=14$. These were separate runs of the same Lean implementation. The m=14 rerun followed the written source audit. The separate mathematical and computational checks are distinct from these build reruns.

| Case | Original log name and bundled copy | Elapsed (s) | cgroup peak (bytes) | Max RSS (KiB) |
|---|---|---:|---:|---:|
| 10 | [rebuild-m10.log](records/claude-m10.log) | 35.054 | 3,837,734,912 | 882,572 |
| 11 | [rebuild-m11.log](records/claude-m11.log) | 109.296 | 4,225,191,936 | 1,424,488 |
| 14 | [rebuild-r1.log](records/claude-m14.log) | 6543.928 | 25,769,803,776 | 23,904,312 |

Historical log copies have LF line endings. Their audit messages, timestamps and measurements are preserved. The two original $m=13$ logs and all three Claude rerun logs record the measured status and have no `HOST docker_exit` line. The Claude $m=14$ log ends with `INNER_EXIT=0` and a timestamp. The package [contents and provenance](CONTENTS.md) give the staging differences and the original log names and hashes.
