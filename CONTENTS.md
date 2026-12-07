# Contents and provenance

## Included Lean material

The package contains 26 Lean files. Each is byte-for-byte identical to its fixed audit input. The twelve common files match both audited source sets. The SHA-256 of each original audit manifest identifies the input set.

| Fixed input set | SHA-256 of its audit manifest |
|---|---|
| `result-lean-10-13.sha256` | `7d6641c4eef9806c37128f67ea85267867c3e2cf238d54062fee85e9404c3bd9` |
| `result-lean-14-r1.sha256` | `607e7c55f68dd6a80efd035c41034c7de643ca06eb32a176e2b3315e76fa4231` |

### Files staged by the audit

| Profile | Original copy | Package copy | Lake targets |
|---|---|---|---|
| `m10-13` | All 18 Lean files from the original project | The 12 common Lean files and five profile files, 17 Lean files in all | Case, core, window and `boundBench` targets retained. The optional `UlamCases` aggregate target is omitted alongside its sole source. |
| `m14` | All 26 Lean files from the original project | The 12 common Lean files and nine production profile files, 21 Lean files in all | Every original production target and root retained. The production Lake file is byte-identical. |

The package runner stages the Lean files from `formalization/common/` and the selected profile. The profile Lake file, its matching dependency-free manifest, and the shared toolchain selector go into the same build directory. Every retained Lake root has a package source, and the retained modules' package imports resolve within their staged files. These checks compare the files and Lake settings. The complete packaged runs are recorded for $m=10,11,12,13,14$. The shared `lean-toolchain` selector has the same content as the original selectors with an LF line ending.

The original $m=10$ through $13$ manifest used `ulamCases`, while the Lake project is named `ulamMersenne10To13`. The original $m=14$ production runner staged the production Lake file without the pilot manifest, whose name was `ulamLean14Pilot`. The package stages a dependency-free manifest named `ulamLean14Production` with that production file. The $m=14$ wrapper retains the sequential base, left, right and main builds and the controls. It drops the preflight-only branch. The $m=10$ through $13$ audit script keeps its original proof and data checks.

## Exclusions

| Material | Reason |
|---|---|
| `UlamCases.lean` | The optional aggregate only imports the four case modules. Its fixed bytes include one CRLF, which the publication scanner rejects. The case modules are available individually. |
| `Case16383.lean`, `Case14Base.lean`, `Case14Left.lean`, `Case14Right.lean`, and their Lake file, runner and audit | The unsplit $m=14$ attempt defines the same theorem names and hit the native shift limit in the finite check. The audited wide-arithmetic modules provide the production proof. |
| `Pilot.lean`, pilot configurations, preflight checks and timing experiments | These were used to estimate cost or test the runtime. The five case builds and their audit controls use the production paths described above. |
| Older wrappers and their superseded logs | Their scripts or build targets differ from the successful fixed procedures. The stable GPT and Claude records are linked in the reproduction instructions. |
| `near-reference.py`, intermediate notes and auditor scratch files | These are outside the packaged Lean build. The supplementary reference check also depends on files from its original workspace. |
| Lean distribution archive, build outputs and temporary files | The official binary archive is acquired and verified separately. Every replay creates its own build directory. |

## Historical log source identities

The bundled files in `records/` preserve the historical logs' text with LF line endings. The digests in this table are for the original files, before line-ending normalization. The package manifest hashes the distributed copies.

| Bundled copy in `records/` | Original basename | Original SHA-256 |
|---|---|---|
| `gpt-m10.log` | `clean-r1-m10.log` | `ed992b4eed2c6a5037aba839d5e17400002bf8345761d82efb3fac25f61a6dad` |
| `gpt-m11.log` | `clean-r1-m11.log` | `ffbc160c8144fe4dd03171db223014a27121646486e583ee1624024f77b7105b` |
| `gpt-m12.log` | `clean-r1-m12.log` | `d136c91b9183e6f747ed2bec6c42d52d73e29d9a88fa5643bb51888aff0d545e` |
| `gpt-m13-proof.log` | `clean-m13-proof.log` | `5cc5370f1230bb1f009a6390cb6f9dd473031b9680578d5d0f7dc5131bf04c00` |
| `gpt-m13-negative.log` | `clean-m13-negative.log` | `707c7b81b0f92c5f4618069230120a358a83101e07cdcf20c5c4ae29bbfef64c` |
| `gpt-m14.log` | `clean-14-wide-proof-r1.log` | `3fe7ca434286f3c5e048745ebcee8a6c712ace52bfa2d6d4e6005b3bb0589925` |
| `claude-m10.log` | `rebuild-m10.log` | `c6409ad4c1a7035fb39f2ce65647f9d8d498a07b7354b14ff0190b23c3035819` |
| `claude-m11.log` | `rebuild-m11.log` | `67be962d670ee8d63c53a176ce5591b2304c0902da58005311974a79b061f202` |
| `claude-m14.log` | `rebuild-r1.log` | `5585e3926bc1a2482771fba18d6db403310df7b3b0a4640ec9d21474ddb31248` |

## Package-layout log names

The package-layout logs keep the original bytes under the distributed basenames below.

| Distributed basename | Original basename |
|---|---|
| `package-m10.log` | `publish-61-m10.log` |
| `package-m11.log` | `publish-61-m11.log` |
| `package-m12.log` | `publish-61-m12.log` |
| `package-m13-proof.log` | `replay1-m13-proof.log` |
| `package-m13-negative.log` | `replay1-m13-negative.log` |
| `package-m14.log` | `replay1-m14.log` |

## Distributed files

Sizes are in bytes. `MANIFEST.sha256` covers the distributed files other than itself.

| File | Bytes |
|---|---:|
| .gitattributes | 8 |
| .gitignore | 17 |
| CONTENTS.md | 7,986 |
| LICENSE | 1,073 |
| MANIFEST.sha256 | 5,636 |
| README.md | 9,619 |
| REPRODUCE.md | 9,145 |
| formalization/common/Base.lean | 2,996 |
| formalization/common/Blocks.lean | 4,501 |
| formalization/common/Convolution.lean | 4,499 |
| formalization/common/Fast.lean | 5,017 |
| formalization/common/Finite.lean | 8,397 |
| formalization/common/General.lean | 7,725 |
| formalization/common/Middle.lean | 5,509 |
| formalization/common/OddPairs.lean | 4,582 |
| formalization/common/Packed.lean | 5,552 |
| formalization/common/PairCount.lean | 5,217 |
| formalization/common/Prefix.lean | 4,702 |
| formalization/common/WindowFast.lean | 2,369 |
| formalization/lean-toolchain | 25 |
| formalization/m10-13/Bench.lean | 2,972 |
| formalization/m10-13/Case1023.lean | 1,386 |
| formalization/m10-13/Case2047.lean | 1,394 |
| formalization/m10-13/Case4095.lean | 1,399 |
| formalization/m10-13/Case8191.lean | 1,700 |
| formalization/m10-13/lake-manifest.json | 159 |
| formalization/m10-13/lakefile.toml | 584 |
| formalization/m14/Case14BaseWide.lean | 148 |
| formalization/m14/Case14Core.lean | 8,233 |
| formalization/m14/Case14Defs.lean | 718 |
| formalization/m14/Case14DefsWide.lean | 587 |
| formalization/m14/Case14LeftWide.lean | 159 |
| formalization/m14/Case14RightWide.lean | 173 |
| formalization/m14/Case16383Wide.lean | 1,181 |
| formalization/m14/Negative14.lean | 528 |
| formalization/m14/Wide14.lean | 7,290 |
| formalization/m14/lake-manifest.json | 161 |
| formalization/m14/lakefile.toml | 841 |
| records/claude-m10.log | 6,457 |
| records/claude-m11.log | 6,332 |
| records/claude-m14.log | 23,485 |
| records/gpt-m10.log | 6,470 |
| records/gpt-m11.log | 6,344 |
| records/gpt-m12.log | 6,355 |
| records/gpt-m13-negative.log | 3,307 |
| records/gpt-m13-proof.log | 4,707 |
| records/gpt-m14.log | 20,990 |
| records/package-m10.log | 6,625 |
| records/package-m11.log | 6,503 |
| records/package-m12.log | 6,513 |
| records/package-m13-negative.log | 3,485 |
| records/package-m13-proof.log | 4,884 |
| records/package-m14.log | 21,121 |
| scripts/audit-14-wide.sh | 1,915 |
| scripts/audit.sh | 1,451 |
| scripts/extract-zstd.c | 917 |
| scripts/fetch-lean.ps1 | 1,010 |
| scripts/measure-14.py | 1,290 |
| scripts/measure.py | 873 |
| scripts/offline.sh | 1,516 |
| scripts/reproduce.ps1 | 2,415 |
