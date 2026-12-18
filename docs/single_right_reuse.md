# Faster verification and local reuse after a split

14 December 2026 · Lean 4.34.1 · [Combined proof](../TurmiteLean/Highways/SingleRight/ReuseProgress.lean) · [Axiom audit](single_right_reuse_data/audit.txt) · [Remaining lengths](single_right_reuse_data/outstanding.csv)

**Lean has verified another 24 lengths from blank, reducing the open list from 608 to 584.** The faster checker took about one third of the time in two matched benchmarks. Sharing the winning corner across lengths is possible even after a split, but checking that the sharing is valid cost more than two independent fast replays in the example below.

## Classification

The literal word is n−2 copies of L followed by R and L. The entire square lattice starts at colour zero. The head starts at the origin facing north. All physical clocks count completed moves. A highway repeats by a nonzero translation, with incoming headings and old colours reproduced. Least period also rules out a smaller positional translation lag at any later start.

All [24 new results](single_right_reuse_data/batch.csv) have least period 56n − 52. They cover the 23 shortest entries by right count in the [previous list](single_right_finite_data/outstanding.csv), plus the motivating length 12. In increasing order they are 12, 14, 30, 33, 49, 50, 53, 98, 103, 129, 150, 158, 175, 177, 185, 204, 208, 225, 242, 248, 275, 285, 290 and 311.

| Literal word | Proved least period | Drift | Sufficient physical clock |
|---|---:|---:|---:|
| [`LLLLLLLLLLRL`](../TurmiteLean/Highways/SingleRight/Checked12.lean) | 620 | (2, 2) | 820,665,929 |
| [`LLLLLLLLLLLLRL`](../TurmiteLean/Highways/SingleRight/Checked14.lean) | 732 | (2, −2) | 149,080,268 |

These entry clocks make no claim of earliest onset. The proof now covers **99 of 683** lengths from 7 to 689, including the three exceptions 65, 143 and 283 with least period 80n − 68. Every length from 690 onwards has the ordinary period. **Exhaustiveness remains open.** There are 44 lengths below 65 still to verify.

The new theorems are in `TurmiteLean.Highways.SingleRight.Blank.Reuse`. [ReuseIndex](../TurmiteLean/Highways/SingleRight/ReuseIndex.lean) proves the precise membership test, batch identity, counts and absence of duplicates. [ReuseProgress](../TurmiteLean/Highways/SingleRight/ReuseProgress.lean) proves the new cases, localises any failure, proves the classification off the outstanding list and establishes the following unconditional equivalence.

```lean
theorem finite_iff :
    (∀ n, 7 ≤ n → HasPeriod (n-2) (predicted n)) ↔
    (∀ n ∈ outstanding, HasPeriod (n-2) (56*n-52))
```

Only the separate `classification` and `iff_exception` corollaries assume the outstanding ledger observations. They ask for specific physical poses, clocks, patch values and clear forward regions. A proof at a different entrance phase is sufficient for the equivalence. The 584 remaining ledger targets total **162,624,618,624** completed rights. The new batch removed 264,071,808 rights, about 0.16% of the recorded work, despite closing nearly 4% of the input lengths.

## What can be reused?

For n = m+2 write s = m+1 for the distance just after R. In departure order let the four distances to the next R be a, b, c, d. A compressed step completes q full left circuits, then j more left turns and a right. Here q is the minimum distance and j the first index attaining it. The physical cost is 4q+j+1 moves.

* [LocalReuse](../TurmiteLean/Highways/SingleRight/LocalReuse.lean) proves that **after a right, d = s**. The fourth corner is the site just reset. The three earlier distances are at most s, so the fourth corner cannot win even in a tie. The exact triple (a,b,c) determines all four new distances, elapsed time and relative winning direction for that length.
* [Window.copy and Window.outside](../TurmiteLean/Highways/SingleRight/Window.lean) prove a sufficient condition for transferring a whole same-length segment by translation or quarter-turn rotation. The starting poses must correspond and the initial distances must match on a patch covering the source's examined squares. The rest of the tapes may differ. The result transfers the endpoint pose, elapsed clock and final patch. Outside that patch each original field is preserved. The theorem requires exact starting grids, a valid source run, the 12-bit bound and a target column margin at least the segment length. The margin is a sufficient condition for this representation.
* [LocalTransfer](../TurmiteLean/Highways/SingleRight/LocalTransfer.lean) proves a different rule across lengths. Encode a distance x as min(2x, 2(s−x)+1). Even values describe distances from zero, odd values describe deficits from reset. The code is invertible given s. Matching triples preserve comparisons and ties, so the same winning index works at the second length. Its writes and physical cost use its own distances.

### A checked return to agreement

[Shared](../TurmiteLean/Highways/SingleRight/Shared.lean) computes the winner once per pair of matching triples. Both guards and both reset corners are checked. [Rejoin](../TurmiteLean/Highways/SingleRight/Rejoin.lean) proves the following for two literal blank starts.

* After 68,740 completed rights both incoming headings are east. After the next right the length-63 walker faces east and the length-64 walker faces south.
* From 73,931 to 75,827 completed rights the two walkers have equal positions and headings at all 1,897 boundaries. Every one of the intervening 1,896 decisions has equal encoded triples and a common winner.

| Length | Starting clock | Ending clock | Elapsed moves |
|---:|---:|---:|---:|
| 63 | 4,918,993 | 5,051,553 | 132,560 |
| 64 | 4,997,221 | 5,131,889 | 134,668 |

The durations differ by **2,108**. Equal boundary poses are compatible with different numbers of left circuits. Neither length is discharged by this transient result. The proof does not require the split to be the first or the shared window to be maximal.

## How often do local computations repeat?

These are external measurements. The [distance walker](../scripts/single_right_reuse/local.cpp) and [colour walker](../scripts/single_right_reuse/sliding.cpp) each ran through every recorded right count in the original 608-length list. Both checked the pending right's physical clock, position and heading. Only the sampled windows were analysed for reuse. No survey result authorises a Lean checkpoint.

For each length let B be one plus the larger of its two [neighbouring common-prefix lengths](single_right_finite_data/outstanding-prefixes.csv), using zero for a missing neighbour. If N is the target right count and W = 65,536, take W transitions starting at B, floor((B+N−W)/2) and N−W. Thus each sample starts after the corresponding split. The three windows are disjoint for every length. They contain 119,537,664 sampled transitions, weighted equally by length. The sample is deterministic and deliberately includes the entrance region.

### Fixed blocks

For each k, partition each window into disjoint k-turn blocks. An exact repeat has the same sequence of k three-distance inputs as an earlier block in the window. A cross-length match has the same sequence of k encoded triples as some block in the corresponding window of the preceding length in the input list. It can occur at another right count. The latter statistic has only 607 targets per window. An exact sequence includes the initial value of every first-examined site except the known reset corner. Comparing it event by event can itself be expensive.

| k | Earlier exact repeat | Encoded match across lengths | Same winner sequence across lengths |
|---:|---:|---:|---:|
| 1 | 18.2974% | 25.3706% | 100% |
| 4 | 0.8618% | 2.9934% | 100% |
| 16 | 0.5218% | 1.6228% | 2.6809% |
| 32 | 0.3799% | 1.3122% | 2.2139% |

The [fixed-block data](single_right_reuse_data/samples.csv) give counts of target blocks. The columns `exact` and `path` count repeats within the window. The columns `prior_template` and `prior_path` count matches to the preceding length. A recurring sequence of winners alone gives insufficient information about the grid and clock.

### Every offset, blocks of 32

The [independent pass](single_right_reuse_data/sliding.csv) reproduced the two fixed 32-turn counts in every one of the 1,824 windows, then tried all 65,505 possible starts per window. A hash only locates candidates. All 32 triples are compared for equality. A same-length source must end before the target starts or exactly at its start. Each source may be reused. Taking the earliest available target and then skipping 32 turns maximises disjoint coverage because all intervals have equal length. These are opportunity counts before lookup, guarding and proof costs.

| Window | Same-length exact blocks | Coverage | Cross-length encoded blocks | Coverage |
|---|---:|---:|---:|---:|
| After the split | 65 | 0.00522% | 164,116 | 13.20177% |
| Middle | 12 | 0.00096% | 191 | 0.01536% |
| Final | 24,452 | 1.96373% | 1,360 | 0.10940% |
| All | 24,529 | 0.65664% | 165,667 | 4.44218% |

The ordinary highway contains 42 rights per full period. For each window, scan backwards while the encoded triple equals the one 42 places earlier. Of the 24,529 disjoint same-length repeats, **only 114** end before or at the start of that matching suffix. This diagnostic does not certify onset. It helps explain why an exact block cache looks more promising near the recorded entrance than in the middle of the transient.

In the sliding file, `own_hits` and `prior_hits` count all matching starts, and the corresponding `blocks` counts enforce disjoint targets. `lag42_suffix` counts consecutive successful comparisons at the end. `own_before_suffix` restricts the exact repeats to the earlier part of the window. The study leaves open other source lengths, longer histories, variable block sizes, and symbolic descriptions that recognise more than this exact encoding.

## Faster kernel checking

[DeltaRows](../TurmiteLean/Highways/SingleRight/DeltaRows.lean) proves that XORing the two packed changes is equal to rewriting the whole row at the two affected digits. The encoding mask cancels. [QuickMachine](../TurmiteLean/Highways/SingleRight/QuickMachine.lean) starts each checkpoint with one ordinary advance. Subsequent advances use three reads, two comparisons, the two row changes and a count of upward hops. After i diagonal hops with u upwards the vertical coordinate is the initial value plus 2u−i. The continuation passes individual fields to the next step.

[QuickStep.one](../TurmiteLean/Highways/SingleRight/QuickStep.lean) proves one transition. [QuickSound.fast_eq](../TurmiteLean/Highways/SingleRight/QuickSound.lean) proves agreement with the original iteration on an exact input grid for s < 4096 when the final guard succeeds. The guard proof propagates success backwards. [QuickChunks](../TurmiteLean/Highways/SingleRight/QuickChunks.lean) uses the original walker to propose numerals. Lean checks the fast equalities by reduction. Every join must identify both full grids, and the proof starts at the literal blank grid. The endpoint tests and least-period arguments are unchanged.

The new batch used **32,249 checkpoints** in **279 segments**. Its segment objects occupied 5.92 GiB and proposed grid files about 272 MiB. [Negative controls](../scripts/single_right_reuse/controls.py) accept a correct length-13 join and reject a missing right, an incorrect clock and a changed digit off the focus.

### Timings on the M2 MacBook Air

The [scalar benchmark](single_right_reuse_data/benchmark.csv) measured 65,536 completed rights at length 242 with offset 246. Each cell gives the median of three runs in rotating order. Times include proposal generation within Lean, elaboration, kernel checking and object output. Each trial compiled a fresh file. These are local measurements on the M2, with no inference about the M5 Pro.

| Start | Original, 2,048 | Fast, 2,048 | Fast, 8,192 |
|---|---:|---:|---:|
| Blank | 16.630 s | 5.524 s | 6.252 s |
| After 3,932,160 rights | 21.770 s | 7.394 s | 6.907 s |

With identical checkpoint sizes the improvements are 3.01× and 2.94×. The batch uses 8,192 to reduce storage. The blank benchmark object shrank from 1,189,760 to 378,704 bytes and the populated one from 2,808,528 to 1,555,664 bytes compared with the original checker.

In the [sharing benchmark](single_right_reuse_data/share_cost.csv), four checks of the same 1,896-turn pair per invocation took a median of **9.106 s with sharing**, **4.147 s with two original walkers** and **1.855 s with two fast walkers**. An empty control took 0.461 s. Four trials rotated the order. Each real check tested both end clocks and guards. The shared version additionally certified all signature matches. These timings start with proposed grid literals. The separate blank-start proof establishes the example. For the task of reaching the two endpoints, recomputing two cheap comparisons was faster than validating a signature at each turn.

**Practical conclusion.** Use independent fast replays for now. The measurements favour testing a single initial patch check for a long reusable segment, especially soon after a split. They give little support for a cache that compares the complete input sequence of short blocks on every step. No speedup for the entire remaining list is assumed.

## Reproduction and verification boundary

Use Lean 4.34.1, Python 3.10 or newer and a C++17 compiler. The [driver](../scripts/single_right_reuse/check.sh) runs from the repository root. The quick check builds the sharing witness, fast checker and new index. It compares the exported length columns to Lean by kernel reduction and runs the negative controls. The numeric targets in the CSV files come from the existing ledger.

```sh
sh scripts/single_right_reuse/check.sh quick
python3 -B scripts/single_right_reuse/witness.py
sh scripts/single_right_reuse/check.sh benchmark
JOBS=3 sh scripts/single_right_reuse/check.sh survey
```

The optional survey runs both external implementations. The benchmark writes new timings into a fresh log directory. To replay one case, the batch driver accepts any length from the 608-length input list. For example, the following builds the length-12 proof.

```sh
python3 -B scripts/single_right_reuse/batch.py --length 12 --jobs 3 --logs .lake/recheck12
```

For a complete build from source, allow many hours and ample disk space. The complete local SingleRight build cache occupied about 87 GiB plus several GiB of proposals. The full script also rebuilds the preceding batches in dependency order. Keep parallelism bounded.

```sh
JOBS=3 sh scripts/single_right_reuse/check.sh all
sh scripts/single_right_reuse/check.sh replay
```

The [audit](single_right_reuse_data/audit.txt) reports only the standard Lean axioms or a subset. Every new checkpoint went through the kernel in the build. The [second pass](single_right_reuse_data/replay.txt) covers 37 modules including the general proofs, 63/64 example, joined results and final reduction. It omits a second replay of the 279 large segment modules. The default Lake target and CI remain unchanged.

This is a literal word-walker calculation separate from the LLRR reconstruction manuscripts. No additional manuscript assumption is used. The new period cases and the 63/64 example are outside the length range of the validated Golly bridge. The two external scouts provide independent numerical checks. No Golly run is claimed.
