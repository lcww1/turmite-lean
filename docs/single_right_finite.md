# The single-right classification is down to 608 lengths

**Follow-up.** [Local reuse and faster verification](single_right_reuse.md) closes another 24 lengths and reduces the outstanding list to 584. This page records the 608-length input to that investigation.

14 December 2026 · Lean 4.34.1 · [Combined theorem](../TurmiteLean/Highways/SingleRight/FiniteProgress.lean) · [Audit](single_right_finite_data/audit.txt) · [Remaining lengths](single_right_finite_data/outstanding.csv)

**Lean has verified 45 more blank orbits.** Every one has least translation period 56n − 52. The proof now covers 75 of the 683 lengths from 7 through 689, plus every length from 690 onwards. The three confirmed exceptions remain 65, 143 and 283, with least periods 5,132, 11,372 and 22,572 respectively.

The [earlier reduction](single_right_classification.md) listed 653 possible failures. The [new list](../TurmiteLean/Highways/SingleRight/BatchIndex.lean) has 608 distinct lengths, including 51 below 65. **Exhaustiveness remains open in Lean.** In particular the claim that 65 is first still depends on external evidence.

## What is proved

The word is n−2 copies of L followed by R and L. The entire lattice starts at colour zero, with the head at the origin facing north. All times count completed physical moves. A highway repeats positions by a nonzero translation and reproduces headings and old colours. The least period rules out even a smaller positional lag at any later starting time.

The names below are relative to `TurmiteLean.Highways.SingleRight.Blank.Finite`.

| Theorem | Scope |
|---|---|
| `individual` | The 21 previously unresolved lengths with fewer than five million completed rights in the ledger |
| `interval` | 24 lengths covered by seven pairs of checked endpoint trajectories |
| `additional` | The ordinary formula for all 45 lengths in [this batch](single_right_finite_data/batch.csv) |
| `count`, `nodup`, `below65` | The outstanding list has 608 distinct entries, 51 of them below 65 |
| `failure_location`, `verified` | For n ≥ 7, every possible failure of the classification lies in the outstanding list |
| `finite_iff` | The full classification is equivalent to the ordinary formula on the 608 outstanding lengths |
| `classification`, `iff_exception` | Conditional on the proposed physical observations at exactly those lengths |

The first six rows of this table require no simulation hypothesis. The equivalence allows any proof of the ordinary formula at a remaining length, including an entrance at another phase. The last row gives a sufficient route using the existing ledger.

```lean
theorem finite_iff :
    (∀ n, 7 ≤ n → HasPeriod (n-2) (predicted n)) ↔
    (∀ n ∈ outstanding, HasPeriod (n-2) (56*n-52))
```

The individual cases are [11, 21, 27, 32, 46, 62, 71, 116, 117, 118, 131, 135, 137, 138, 151, 164, 181, 190, 191, 196 and 222](../TurmiteLean/Highways/SingleRight/BatchShort.lean). The interval results are below. The clocks in the source are sufficient times, with no claim of earliest onset.

| Range | Completed rights per endpoint | Drift |
|---|---:|---:|
| [293–294](../TurmiteLean/Highways/SingleRight/Block293.lean) | 7,820,416 | (2, 2) |
| [492–493](../TurmiteLean/Highways/SingleRight/Block492.lean) | 38,072,320 | (−2, −2) |
| [494–496](../TurmiteLean/Highways/SingleRight/Block494.lean) | 38,072,320 | (−2, −2) |
| [507–508](../TurmiteLean/Highways/SingleRight/Block507.lean) | 47,047,040 | (2, −2) |
| [533–535](../TurmiteLean/Highways/SingleRight/Block533.lean) | 37,072,768 | (−2, 2) |
| [558–562](../TurmiteLean/Highways/SingleRight/Block558.lean) | 53,220,736 | (2, 2) |
| [574–580](../TurmiteLean/Highways/SingleRight/Block574.lean) | 43,654,784 | (2, 2) |

[IntervalFamily](../TurmiteLean/Highways/SingleRight/IntervalFamily.lean) generalises the previous interpolation argument. Each pair must agree on the winning corner at every compressed step and at the pending right. The proof checks the physical clock, the candidate splits and their unequal halves, the distances to the next right on the patch and the full infinite forward region. [PairFiles](../TurmiteLean/Highways/SingleRight/PairFiles.lean) joins independently checked segment equalities. The kernel must identify both entire grids at each join. A scout supplies grid margins and C++ supplies proposed starting numerals. An incorrect proposal cannot authorise a join.

## Why 492–496 needs a split

All five entries end at (−458, 125) facing east after 38,072,320 completed rights. Yet the sufficient clocks for three consecutive lengths are

| n | Physical clock at the pending right | Increase |
|---|---:|---:|
| 492 | 18,920,760,599 | |
| 493 | 18,959,219,123 | 38,458,524 |
| 494 | 18,997,678,303 | 38,459,180 |

The increases differ by **656 moves**. If the winning corners agreed throughout, the physical clocks would be affine in n. The first pair agrees throughout, so the contradiction forces 493 and 494 to differ at some earlier right. [NecessarySplit](../TurmiteLean/Highways/SingleRight/NecessarySplit.lean) proves this from the kernel-checked clocks. The [external scan](single_right_finite_data/prefixes.csv) places the first disagreement after 37,239,272 completed rights. That exact index is a computational finding. Lean proves existence of a disagreement and excludes a single shared trajectory for the full five-length range.

## How much can sharing save?

[CommonPrefix](../TurmiteLean/Highways/SingleRight/CommonPrefix.lean) proves that if two guarded runs from blank agree on headings after every right through a given depth, all intermediate lengths agree too. One step goes around a unit square, making complete left laps and zero to three extra left turns before R. The next heading identifies which corner won. Once two neighbouring lengths split, a wider interval containing both cannot have a shared prefix through that depth.

The [survey](../scripts/single_right_finite/study.py) compared all 652 neighbours of the original ordered list of 653 lengths. Nineteen pairs agreed through the pending right. The covered lengths above include every such pair. The scan also checked that an adjacent match through the shorter recorded count always had equal counts at both ends. This matters when counting shared work, because a shorter finished run could otherwise disappear inside a longer group.

At any depth, k consecutive active lengths with the same prefix have k−1 matching neighbour edges. One hypothetical representative would save k−1 transitions. A method that keeps both endpoints would save max(k−2, 0), one per adjacent pair of matching edges. Summing over depths gives the sum of common-prefix lengths in the first case and the sum of successive pairwise minima in the second. The script independently recomputes both totals by grouping active edges.

| Strategy on the original 653 lengths | Completed rights saved | Share |
|---|---:|---:|
| Ideal single representative per common prefix | 15,180,395,845 | 9.260% |
| Ideal two-endpoint interpolation | 13,277,143,710 | 8.099% |

These estimates depend on the external prefix scan. They exclude clock bookkeeping, reconstruction of intermediate grids, proof joins and boundary checks. They measure transitions, with no claim of a corresponding wall-clock speedup. They apply only to sharing identical prefixes. Reuse of local behaviour **after** a split is a separate possibility.

This batch accounts for 1,047,772,544 recorded rights. The paired proofs and individual runs checked 594,691,328 rights directly, saving 453,081,216. The remaining 608 ledger targets still total **162,888,690,432** completed rights. The measured bound on prefix sharing makes the cost of a single checked transition, and reuse after branches diverge, the main questions for the next investigation.

## Can any of the remaining 608 share an entire prefix?

**The numerical survey finds no such pair.** Each of the [607 neighbouring pairs](single_right_finite_data/outstanding-prefixes.csv) diverged before the earlier of its recorded right counts. The new list creates 23 adjacencies absent from the baseline. A [separate colour-based walker](../scripts/single_right_finite/cross.cpp) checked the first differing corner or full agreement, both clocks and the head pose for all 675 distinct comparisons across the two lists. It scores each possible winning corner by 4d+j, using physical colours with the wrap state represented by −1. The primary scout uses two remaining-distance fields and walks around the corners in departure order.

[Lean proves the neighbour reduction](../TurmiteLean/Highways/SingleRight/Neighbours.lean) for arbitrary right-turn budgets. If two endpoints agree through the earlier target, every intervening length shares that prefix. Subdivide towards the endpoint with the earlier target. The smaller pair's minimum budget cannot increase. Iterating gives a pair of neighbours with complete agreement. The proof applies to the exact outstanding list. The 607 observed divergence depths are external evidence, with no role in the kernel proof of the 45 new periods.

The ideal two-endpoint calculation on the remaining list saves 12,357,630,175 of 162,888,690,432 right turns, or **7.587%**. Even with free checkpoint reconstruction, that leaves 150,531,060,257. The longest shared prefix in this survey was 121,718,574 rights for 678 and 679. No conclusion about a fourth exceptional period follows from the divergence of two transients. These bounds concern the current entrance times and exact shared prefixes only. They leave open the possibility of reusing local computations after a divergence.

## Reproduction

Use the repository root, Lean 4.34.1, Python 3.10 or newer and a C++17 compiler. The index script checks the exact length columns of the two work lists against their Lean definitions. Movement counts and target periods are copied from the earlier ledger. The scout rerun is optional and independent of every theorem.

```sh
sh scripts/single_right_finite/check.sh quick
sh scripts/single_right_finite/check.sh survey
sh scripts/single_right_finite/check.sh outstanding-survey
sh scripts/single_right_finite/check.sh cross
```

For all the long certificates, use the script so that untrusted inputs are generated before compilation and parallelism is bounded. It includes the earlier proofs. The selector `short` runs the 21 individual cases, and the first length of any pair in the table selects its interval. Allow many hours and substantial disk space. The complete local SingleRight object cache occupied about 82 GiB with a further 2.5 GiB of proposed inputs. The long runs used low-priority jobs.

```sh
JOBS=3 sh scripts/single_right_finite/check.sh all
```

The default Lake target is unchanged. After building the long proofs, the combined target and audit can be rerun directly.

```sh
lake build TurmiteLean.Highways.SingleRight.FiniteProgress
lake env lean scripts/single_right_finite/Audit.lean
lake env leanchecker --verbose TurmiteLean.Highways.SingleRight.FiniteProgress
```

The [audit](single_right_finite_data/audit.txt) lists only Lean's standard axioms or a subset. All checkpoint equalities were checked in the build. The [separate replay](single_right_finite_data/replay.txt) covered the new general proofs, profile checks, joined modules and final reduction. It did not repeat every individual large checkpoint. The new lengths are beyond the independently validated Golly bridge's range of one through eight. The LLRR manuscripts and simulations are unchanged.
