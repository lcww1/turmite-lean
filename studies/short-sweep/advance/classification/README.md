# Blank-start proofs for single-right lengths 41 and 45

Lean now verifies the predicted least highway periods for lengths **41 and 45** from blank. The full classification is equivalent to checking **572** ordinary lengths. To establish whether 65 is the first failure of the ordinary period law for lengths at least 7, **32** cases remain. Both questions are open.

| Result | Lean source | Unresolved lengths | Below 65 |
|---|---|---:|---:|
| Union of both prior batches | [Index](lean/TurmiteLean/Highways/SingleRight/CombinedIndex.lean) · [Proof](lean/TurmiteLean/Highways/SingleRight/CombinedProgress.lean) | [574](data/combined.csv) | [34](data/combined-low.csv) |
| After verifying 41 and 45 | [Index](lean/TurmiteLean/Highways/SingleRight/FrontierIndex.lean) · [Proof](lean/TurmiteLean/Highways/SingleRight/FrontierProgress.lean) | [572](data/frontier.csv) | [32](data/frontier-low.csv) |

## What the reduction means

In the terminology of the single-right development, a word of length `n` is `L^(n−2)RL` with the right turn at old colour n−2. Start at the origin facing north on the all-zero grid. The ordinary least translation period is conjectured to be `56n−52`. The full prediction uses 80n−68 at lengths 65, 143 and 283. The initial-interval question concerns lengths 7 through 65. Shorter words have different hypotheses.

* `finite_iff` equates the full predicted least-period law for all `n ≥ 7` with the ordinary least-period law on the displayed work list.
* `first_iff` asks whether 65 is the first failure of a translated path with lag `56n−52`. It suffices, and is necessary, to establish such a path at every listed length below 65. A translated path alone need not have least period equal to that lag.
* `least_first_iff` gives the corresponding equivalence for the stronger least-period statement. `least_first` supplies a sufficient condition in terms of actual recorded entrances for just the low list. The antecedent is still open.
* `failure_location` confines any counterexample to the full prediction to the corresponding work list. An item on the list is an unresolved obligation, with no implication that it is exceptional.

The unconditional equivalences use the orbit, path and minimality definitions already formalised in the [pinned classification](https://github.com/lcww1/turmite-lean/blob/56b2de7639d43bfc49d7fc929bc225a9afd0a76f/docs/single_right_classification.md). They do not assume external trajectory measurements. [Queue.lean](lean/TurmiteLean/Highways/SingleRight/Queue.lean) proves exact increasing work lists and compares the 32 remaining low physical clocks and periods with the formal ledger. The scheduling CSV additionally records right-turn counts drawn from the entrance data.

## Two blank-start proofs

| Length | Physical clock | Completed rights | Least period | Drift | Segments |
|---:|---:|---:|---:|---:|---:|
| [41](lean/TurmiteLean/Highways/SingleRight/Checked41.lean) | 2,982,322,468 | 72,204,928 | 2,244 | (+2, −2) | 74 |
| [45](lean/TurmiteLean/Highways/SingleRight/Checked45.lean) | 3,520,820,661 | 77,680,384 | 2,468 | (+2, +2) | 80 |

Each proof uses the fast checker with up to 983,040 completed rights per part and 8,192 per inner block. The independent C++ generator only proposes boundary grids. The first part starts from blank. The Lean join checks every neighbouring pair of full grids, and the final proof verifies the entrance, protected region and least period. The displayed clocks are certified witnesses. Earlier entrances have not been excluded.

| Length | Build CPU h | Replay CPU h | Parts GB | Final join MB | Final join CPU s |
|---:|---:|---:|---:|---:|---:|
| 41 | 2.38 | 2.12 | 2.996 | 112.1 | 14.6 |
| 45 | 2.57 | 2.26 | 3.240 | 135.8 | 17.9 |

CPU totals sum the cost of independent parts. Part and join sizes are retained Lean objects in decimal units.

## Which checker to use

The two probes used the last 65,536 completed rights before each recorded entrance. The fast checker reads a proposed populated grid. The rolling command extends a checked one-right seed from the preceding proposal. [Cross41](evidence/benchmark/Cross41.lean) and [Cross45](evidence/benchmark/Cross45.lean) require the kernel to match the entire initial and final grids including clocks across both chunk sizes and both algorithms. These comparisons exercise short blocks. The blank-start results above depend on the complete chains.

| Length | Mode | Chunk | Build s | Replay s | Elapsed s | CPU s | Peak MB | Object MB |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 41 | Fast | 4,096 | 10.35 | 8.39 | 18.73 | 17.44 | 1,053 | 6.65 |
| 41 | Rolling | 4,096 | 16.18 | 15.69 | 32.24 | 29.63 | 1,167 | 3.45 |
| 41 | Fast | 8,192 | 8.87 | 7.60 | 16.47 | 16.39 | 1,134 | 5.32 |
| 41 | Rolling | 8,192 | 15.08 | 14.59 | 29.67 | 29.57 | 1,280 | 3.24 |
| 45 | Fast | 4,096 | 10.30 | 9.10 | 19.40 | 17.70 | 1,039 | 5.74 |
| 45 | Rolling | 4,096 | 19.30 | 18.34 | 37.64 | 31.94 | 1,114 | 3.73 |
| 45 | Fast | 8,192 | 9.85 | 9.15 | 19.00 | 17.01 | 1,123 | 4.54 |
| 45 | Rolling | 8,192 | 19.11 | 18.37 | 37.48 | 32.07 | 1,300 | 3.54 |

Times are medians of three single-thread runs on a shared M5 Pro. The elapsed-time column takes the median of each paired total. Peak RSS is the largest single-process measurement. Checks include independent `leanchecker` replay. The rolling probe omits the one-time construction of its seed, and the fast probe omits the external proposal generation. Background workload varied, so CPU and elapsed times are reported separately.

At length 41 the full proposal run generated 73 text grids (183.2 MB) in 2.01s, with peak RSS 5.4 MB. At length 45 the full proposal run generated 79 text grids (209.4 MB) in 2.19s, with peak RSS 6.1 MB. The benchmark wrappers imported 1,497 modules for the fast checker, including 51 from the project. The rolling wrappers imported 1,500 including 53 from the project and one seed. Standard Lean libraries dominate both totals.

## Why joins matter at 23

At the end of length 23, 32 consecutive blocks of 8,192 rights span 262,144 rights. The experiment keeps the physical states fixed while separating the cost of importing modules from joining the block statements. These short blocks stress dense boundaries. They do not model the full workload per standard part.

| Imported parts | Import alone s | Direct join s | Named join s | Direct peak MB | Named peak MB | Direct bytes | Named bytes |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1.18 | 2.74 | 1.15 | 972 | 892 | 24,968,048 | 4,904 |
| 4 | 1.15 | 5.73 | 1.17 | 1,058 | 917 | 49,074,264 | 6,696 |
| 8 | 1.12 | 12.53 | 1.16 | 1,229 | 968 | 97,285,824 | 10,280 |
| 16 | 1.18 | 28.10 | 1.18 | 1,573 | 1,073 | 193,709,352 | 17,456 |
| 32 | 1.14 | 61.37 | 1.24 | 2,256 | 1,278 | 386,568,168 | 31,792 |

Each timing is the median elapsed build plus replay for that module over three trials. Import-only modules contain no join proof. The final columns count the join object alone.

[Grouping.lean](tools/Grouping.lean) gives each starting and ending grid a transparent definition in the module where it was checked. A small theorem refers to those names and uses the original block proof. The kernel must still compare neighbouring grids by conversion. This keeps large literal states out of the downstream proof terms. The original fast checker remains unchanged.

Across all 32 leaf objects the new names cost 40,960 extra bytes. Including the join, storage fell from 797.83 MB to 411.33 MB. Naming also moved some work to the leaves, from 164.3 to 196.6 CPU seconds. One pass over each leaf set plus the corresponding median join took 224.1 and 197.8 CPU seconds respectively. Leaf elapsed totals were 165.8 and 245.9 seconds under different system loads. The evidence for lower storage is stronger than the evidence for a total speed gain.

The kernel checked the [direct and named statements](evidence/benchmark/SameNamed23.lean) agree. It [rejected a deliberately missing block](evidence/benchmark/gap.log). The [stock join test](evidence/benchmark/PrefixWhole.lean) proves the same first 65,536 rights from blank by both routes. These tests give no complete length-23 highway proof. The independent Golly bridge covers literal words of length 1 through 8, outside this comparison.

A second experiment grouped eight named parts at a time and then joined the four groups. Peak RSS across those five joins was 970 MB, with 48,184 retained bytes and a median 5.54 seconds for a serial pass. [The grouped result has the same statement](evidence/benchmark/SameGrouped23.lean). The two levels are worth considering if the single-join memory limit becomes binding.

## Budget for the remaining initial interval

The 32 remaining lengths require 8,721,683,456 completed rights at the published clocks. The largest job by right count, length 23, needs 942,338,304. Its three regular-size samples use parts 0, 479 and 957 of 959, with the last partial part excluded.

| Length-23 part | CPU s | Elapsed s | Peak MB | Object MB |
|---:|---:|---:|---:|---:|
| 0 | 197.92 | 242.96 | 1,361 | 38.71 |
| 479 | 415.08 | 420.91 | 1,588 | 102.93 |
| 957 | 434.51 | 435.36 | 1,609 | 114.33 |

| Hypothetical throughput on all 32 lengths | CPU s per million rights | Core-hours | Days at five fully occupied cores |
|---|---:|---:|---:|
| Pooled complete runs at 41 and 45 | 224.1 | 543 | 4.5 |
| Mean of three length-23 samples | 355.2 | 861 | 7.2 |

A coarse storage calculation gives 81.8 GB of segment objects alone at 23 if all 959 parts averaged the size of the three samples. The last part is shorter. Checkpoint text, the final join, imports and archives need additional space.

These are sensitivity calculations. They omit the final joins, generation, queue overhead, transient memory pressure, retries and other concurrent work. The sampled cases do not determine the cost of the other 31 lengths. Next test a complete word with named endpoints and independently replay it. Length 9 is the shortest remaining job by completed rights. Before attempting all of 23, test progressively larger named joins, measure disk use on regular parts and arrange enough storage for the entire import chain.

## Evidence and scope

The base is [the 584 reduction](https://github.com/lcww1/turmite-lean/tree/56b2de7639d43bfc49d7fc929bc225a9afd0a76f) with [ten non-overlapping low proofs](https://github.com/lcww1/turmite-lean/tree/b52e73a11718d31acadf0cab404f02cb7e20aae1) added. The underlying [608-case reduction](https://github.com/lcww1/turmite-lean/tree/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd) is shared. Lengths 14, 30, 33, 49, 50 and 53 use their fast proofs once. The added rolling lengths are 15, 29, 35, 36, 44, 47, 56, 60, 63 and 64.

The [inherited manifest](evidence/inherited.csv) records 1,606 SHA-256 checked source and object pairs totalling 98,578,068,768 bytes. The shared and fast layers also passed Lake hash checks. The rolling layer matched its earlier build and replay receipts. All 49 overlapping dependency objects were byte-identical. These checks establish which proof artifacts were reused. They do not constitute a fresh kernel replay of the entire prior history.

The [fresh receipts](evidence/build.csv) cover 163 builds and separate replays, including the 608- and 584-case conclusions, the combined reduction, list checks, all 154 new parts and both blank-start joins. See the [combined](evidence/CombinedAudit.log) and [final](evidence/FrontierAudit.log) statements and axiom audits. Only standard Lean axioms occur. The default Lake target also passed. Long targets were compiled explicitly with the verified import overlay. No imported binary files are needed to read this package.

## Reproduce

From this directory, verify the small evidence package with Python 3.11 or newer.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B tools/analyse.py | cmp - data/analysis.json
~~~

For a source build use a fresh checkout of the pinned 584 branch with Lean 4.34.1, Python and a C++17 compiler. Set `package` to this directory and run from that checkout. The [tested index mode](evidence/index-check.log) installs the overlay and checks the work lists. The measurement mode uses a new work directory and rebuilds the comparisons. The full mode regenerates proposals, builds the historical proof graph from source and replays the additional modules. It is a substantial computation. Allow well over 100 GiB for a clean proof build. On a machine with a research launcher run these commands through that launcher and declare all work directories.

~~~sh
export LEAN_NUM_THREADS=1
sh "$package/tools/rebuild.sh" index
sh "$package/tools/measure.sh" "$PWD/.lake/measure-single-right"
sh "$package/tools/rebuild.sh" all
~~~

[Software versions](evidence/environment.txt) · [Machine-readable comparison](data/analysis.json) · [Benchmark receipts](evidence/benchmark/) · [Proof logs](evidence/proofs/)
