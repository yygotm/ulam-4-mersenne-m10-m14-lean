# Even terms of five Mersenne-seed Ulam sequences in Lean

For each of $m=10,11,12,13,14$, the Ulam sequence $U(4,v)$ with $v=2^m-1$ has exactly four even terms, namely $4$, $2v+4$, $4v+4$ and $F=4v^2+2v-4$. The Lean theorems exclude every even term above $F$ for these five fixed seeds. The first three even terms and the formula for the fourth were already known for the Mersenne family. The conjecture for all $m$ lies outside the scope of this package. [Earlier work](#earlier-work-and-scope-of-the-comparison)

Each theorem uses three finite `native_decide` checks that trust the Lean 4.36.0 compiler and native runtime. Hirotaka Shimizu directed the work, GPT wrote the proof and formalization, and Claude provided AI checks. There has been no human peer review. [Authorship and checks](#authorship-and-checks)

| $m$ | $v$ | Second even term | Third even term | Fourth even term $F$ | Lean module |
|---:|---:|---:|---:|---:|---|
| 10 | 1023 | 2050 | 4096 | 4188158 | [Case1023](formalization/m10-13/Case1023.lean) |
| 11 | 2047 | 4098 | 8192 | 16764926 | [Case2047](formalization/m10-13/Case2047.lean) |
| 12 | 4095 | 8194 | 16384 | 67084286 | [Case4095](formalization/m10-13/Case4095.lean) |
| 13 | 8191 | 16386 | 32768 | 268386302 | [Case8191](formalization/m10-13/Case8191.lean) |
| 14 | 16383 | 32770 | 65536 | 1073643518 | [Case16383Wide](formalization/m14/Case16383Wide.lean) |

The earlier release proves the same form of statement for $v=15,31,63,127,255,511$ using Lean 4.32.0. The `ulam-4-mersenne-m10-m14-lean` repository contains the five cases above and their dependencies for Lean 4.36.0. [Earlier release v1.0.1](https://github.com/yygotm/ulam-4-mersenne-even-terms-lean/releases/tag/v1.0.1)

## Lean statements and trust

`Ulam.U v n` means that `n` belongs to the Ulam sequence with seeds `4` and `v`. In the signatures below, the only hypothesis on `n` is evenness.

```lean
Ulam.Case1023.even_terms (n : Nat) (hn : n % 2 = 0) :
  Ulam.U 1023 n ↔ n = 4 ∨ n = 2050 ∨ n = 4096 ∨ n = 4188158
Ulam.Case2047.even_terms (n : Nat) (hn : n % 2 = 0) :
  Ulam.U 2047 n ↔ n = 4 ∨ n = 4098 ∨ n = 8192 ∨ n = 16764926
Ulam.Case4095.even_terms (n : Nat) (hn : n % 2 = 0) :
  Ulam.U 4095 n ↔ n = 4 ∨ n = 8194 ∨ n = 16384 ∨ n = 67084286
Ulam.Case8191.even_terms (n : Nat) (hn : n % 2 = 0) :
  Ulam.U 8191 n ↔ n = 4 ∨ n = 16386 ∨ n = 32768 ∨ n = 268386302
Ulam.Case16383.even_terms (n : Nat) (hn : n % 2 = 0) :
  Ulam.U 16383 n ↔ n = 4 ∨ n = 32770 ∨ n = 65536 ∨ n = 1073643518
```

In each namespace `four_present` and `not_three` are consequences of `even_terms`. They establish that all four listed terms occur and rule out the corresponding three-term claim.

Each theorem uses three finite `native_decide` computations, `base_checked`, `left_checked` and `right_checked`. The first checks a finite initial interval. The other two check propagation inside disjoint windows. Lean proves the implications from these checks to membership and unbounded exclusion. The closed computations trust the Lean 4.36.0 compiler and native runtime.

The general lemmas `Ulam.u_spec`, `Ulam.Packed.packed_even_terms` and `Ulam.Packed.even_terms14_from` report `[propext, Classical.choice, Quot.sound]`. The case theorems report those three axioms and an axiom from each native computation. The first case reports the following. The other four have the same list with their own case namespaces. [Axiom output and log index](REPRODUCE.md#run-records)

```text
'Ulam.Case1023.even_terms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ulam.Case1023.base_checked._native.native_decide.ax_1_1,
 Ulam.Case1023.left_checked._native.native_decide.ax_1_1,
 Ulam.Case1023.right_checked._native.native_decide.ax_1_1]
```

## Why a finite calculation proves the unbounded statement

The initial calculation checks the odd membership table against the seed and the recurrence. It checks even candidates either by exact representation counts or by requiring two distinct representations throughout the relevant finite ranges. Strong induction transfers the resulting table to `Ulam.U` up to $B_0=256(2^m)^2$, inclusive. [Finite agreement for $m=10$ through $13$](formalization/common/Fast.lean) · [Finite agreement for $m=14$](formalization/m14/Case14Core.lean)

Suppose there is a fifth even term and take the least one. Below it, odd terms above $F$ are governed by the four even summands. Reflect the known odd terms in each of two disjoint windows about the candidate fifth term. If a window gives no representation, the reflected positions of its known terms must be absent. The four-lag rule propagates those absences until they include a consecutive block of length $F/2$ in odd indices, forcing a contradiction with the odd seed. Each window thus gives a distinct representation, which excludes the candidate by the Ulam rule. The source windows $[0,L)$ and $[L,2L)$ are intervals of odd indices $i$, representing the numbers $2i+1$, with $L=32(2^m)^2$. [Unbounded argument](formalization/common/General.lean)

For $m=14$, the three native computations are in separate modules. The wide-integer operations have Lean equality proofs connecting them to the general argument. The two window checks also verify that one fewer propagation round leaves the central block incomplete. [Wide arithmetic](formalization/m14/Wide14.lean) · [Bridge to the theorem](formalization/m14/Case14DefsWide.lean)

## Reproducing the calculations

Run the audit from this directory with PowerShell 7 and Linux Docker. The [reproduction instructions](REPRODUCE.md) give the official Lean download and SHA-256, the pinned GCC image, exact commands and complete run records. Each run starts in an empty build directory. Docker has networking disabled and the combined memory and swap limit checked inside the container. Existing logs are protected by exclusive creation.

GPT built and audited all five cases using the original project layouts. GPT also rebuilt all five cases from empty build directories using the files and scripts distributed here. Claude separately reran the same original build scripts for $m=10,11,14$. The independent reruns used the same Lean implementation. [Run records and package changes](REPRODUCE.md#run-records)

The packaged $m=13$ audit took about 49 minutes at 8 GiB across two containers, plus archive setup for each. The packaged $m=14$ audit took about two hours at 24 GiB, including archive setup. The whole container reached its limit during the $m=13$ proof stage and the $m=14$ audit. Neither run recorded an OOM event. [Timing and memory details](REPRODUCE.md#run-records)

## Earlier work and scope of the comparison

Finch stated the four-term conjecture for the Mersenne family in 1992. Cassaigne and Finch restated it in Conjecture 1.1(b) and discussed a route to the fourth term in Section 6. [Finch, Section 4, Conjecture 3(b)](https://projecteuclid.org/journals/experimental-mathematics/volume-1/issue-1/Patterns-in-1-additive-sequences/em/1048709116.full) · [Cassaigne and Finch, pp. 50 and 59–60](https://emis.de/ft/51998#page=2)

Shunsuke Funayama described a partly computer-assisted proof attempt on 1 November 2026. Eric Andrei Pupaza Mateica and Zixuan He gave computer-assisted fourth-term results for the Mersenne family on 3 December 2026. Pupaza Mateica's theorem also identifies the only even terms below $F$ as $4$, $2v+4$ and $4v+4$. [Funayama, abstract](https://api.datacite.org/dois/10.5281/zenodo.23863879) · [Pupaza Mateica, theorem and corollary](https://github.com/0xeriic/ulam-cassaigne-finch/blob/9ec50a336b9deb9d6e3b0e68d6e3b32c7d423b2d/paper/cf61.tex#L51) · [He, abstract](https://api.datacite.org/dois/10.5281/zenodo.24798751)

Funayama's computational certificates cover eligible seeds up to 107 with three explicit exceptions. Pupaza Mateica's regularity comparison covers pairs with second seed at most 40 and the separate certificate table covers a selection of second seeds from 43 through 91. Arevalo's pinned finite-scan table ends at seed 513 and the pinned certificate list contains none of the five pairs. [Funayama, computational abstract](https://api.datacite.org/dois/10.5281/zenodo.23864256) · [Pupaza Mateica, open-pairs table](https://github.com/0xeriic/ulam-regularity/blob/64c8597856d764e25709620b0877f99331d265e6/paper/table_open.tex) · [Separate certificate table](https://github.com/0xeriic/ulam-cassaigne-finch/blob/9ec50a336b9deb9d6e3b0e68d6e3b32c7d423b2d/paper/cf61.tex#L242) · [Arevalo, finite scan](https://github.com/farev/Matematica/blob/4404f5bd46cd9248807980ea73a8a6467afdb342/conjectures/finch-regularity/data/a4_even_elements.csv) · [Arevalo, certificates](https://github.com/farev/Matematica/blob/4404f5bd46cd9248807980ea73a8a6467afdb342/conjectures/finch-regularity/data/certificates.csv)

The comparison on 8 December 2026 was limited to the two original papers, the registered abstracts and pinned public sources cited above, the earlier six-case release, and a targeted web search for these five seeds and fourth-term values. MathSciNet, zbMATH and Google Scholar were outside the search. This comparison leaves priority beyond the sources checked undetermined.

## Authorship and checks

I chose the problem and directed the work. I am not a specialist in Ulam sequences. GPT developed the proof, implemented the Lean formalization and drafted the package. Claude checked the mathematical and computational arguments, audited the Lean source and results, and reran the three cases identified above. These were AI checks. There has been no human peer review.

Hirotaka Shimizu
