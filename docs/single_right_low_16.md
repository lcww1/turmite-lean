# Blank-start single-right proofs below 65

This checkpoint adds **16 least-period theorems** to the [earlier finite reduction](https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/docs/single_right_finite.md). Each rule is L repeated n−2 times followed by RL. The initial board has colour zero everywhere, with the head at the origin facing north.

The earlier ledger contains 683 lengths from 7 through 689. The finite classification now has 91 checked lengths there and 592 outstanding. The existing proof for all lengths from 690 onward is unchanged. Among the 58 lengths from 7 through 64, 23 are proved and 35 remain.

| n | Completed rights | Physical clock | Least period | Drift |
|---:|---:|---:|---:|---:|
| [49](../TurmiteLean/Highways/SingleRight/Checked49.lean) | 7,054,464 | 350,759,683 | 2,692 | (-2, -2) |
| [53](../TurmiteLean/Highways/SingleRight/Checked53.lean) | 7,584,640 | 408,173,433 | 2,916 | (2, 2) |
| [50](../TurmiteLean/Highways/SingleRight/Checked50.lean) | 9,011,584 | 457,302,371 | 2,748 | (-2, -2) |
| [14](../TurmiteLean/Highways/SingleRight/Checked14.lean) | 10,526,976 | 149,080,268 | 732 | (2, -2) |
| [33](../TurmiteLean/Highways/SingleRight/Checked33.lean) | 10,759,552 | 359,571,426 | 1,796 | (-2, 2) |
| [30](../TurmiteLean/Highways/SingleRight/Checked30.lean) | 11,536,896 | 350,553,697 | 1,628 | (2, 2) |
| [63](../TurmiteLean/Highways/SingleRight/Checked63.lean) | 20,265,856 | 1,290,720,627 | 3,476 | (-2, -2) |
| [35](../TurmiteLean/Highways/SingleRight/Checked35.lean) | 22,433,024 | 792,976,122 | 1,908 | (-2, 2) |
| [44](../TurmiteLean/Highways/SingleRight/Checked44.lean) | 23,848,448 | 1,060,465,133 | 2,412 | (2, 2) |
| [36](../TurmiteLean/Highways/SingleRight/Checked36.lean) | 28,519,552 | 1,036,613,314 | 1,964 | (-2, 2) |
| [47](../TurmiteLean/Highways/SingleRight/Checked47.lean) | 33,760,512 | 1,601,324,508 | 2,580 | (2, -2) |
| [64](../TurmiteLean/Highways/SingleRight/Checked64.lean) | 36,364,288 | 2,349,031,300 | 3,532 | (2, -2) |
| [60](../TurmiteLean/Highways/SingleRight/Checked60.lean) | 40,328,320 | 2,442,816,821 | 3,308 | (2, 2) |
| [56](../TurmiteLean/Highways/SingleRight/Checked56.lean) | 45,273,344 | 2,558,608,914 | 3,084 | (-2, 2) |
| [15](../TurmiteLean/Highways/SingleRight/Checked15.lean) | 55,700,864 | 841,442,357 | 788 | (2, 2) |
| [29](../TurmiteLean/Highways/SingleRight/Checked29.lean) | 67,031,552 | 1,958,462,414 | 1,572 | (-2, 2) |

All new periods agree with 56n−52. The clocks are sufficient entrances from blank. They do not assert the earliest onset. The period is minimal even among positive translations of an arbitrarily late position tail.

## Exactly what changed

* [LowPilot](../TurmiteLean/Highways/SingleRight/LowPilot.lean) discharges the five calibration cases. [LowAfter30_63_35_44_36_47_64_60_56_15_29](../TurmiteLean/Highways/SingleRight/LowAfter30_63_35_44_36_47_64_60_56_15_29.lean) proves the reduction from the previous 608 outstanding lengths to the new 592, including equality with the exact list of lengths in [outstanding.csv](single_right_low_data/30_63_35_44_36_47_64_60_56_15_29/outstanding.csv), its size and absence of duplicates.
* [LowComplete30_63_35_44_36_47_64_60_56_15_29](../TurmiteLean/Highways/SingleRight/LowComplete30_63_35_44_36_47_64_60_56_15_29.lean) composes that reduction with the previous finite equivalence. Its unconditional theorem `complete_iff` identifies the full two-formula law with the ordinary period formula on exactly those 592 entries. The theorem `verified` gives the predicted period outside this reduced work list. The classification and exception corollaries still require the remaining finite observations.
* The previous exception controls at lengths 65, 143 and 283 are unchanged. This checkpoint does not establish that they are the only exceptions.
* [The new cases](single_right_low_data/30_63_35_44_36_47_64_60_56_15_29/newly_checked.csv) and [the remaining low lengths](single_right_low_data/30_63_35_44_36_47_64_60_56_15_29/below65.csv) use the original completed-right order. Lean checks the length column of the complete outstanding list. The other CSV fields are copied from the earlier ledger.

## How the replay works

The first five cases use the existing scalar kernel. For each later case, the [fused step](../TurmiteLean/Highways/SingleRight/Fused/Fast.lean) reads two adjacent 12-bit distances from each focused row. The minimum distance counts complete four-left circuits. Subtracting each pair together and resetting the earliest winning corner avoids redundant row extractions. [The step proof](../TurmiteLean/Highways/SingleRight/Fused/Step.lean) identifies this update with the existing machine for every grid when m+1 < 4096, where m=n−2.

A [continuation-based loop](../TurmiteLean/Highways/SingleRight/Fused/Zip.lean) avoids repeated grid projections. [Delta](../TurmiteLean/Highways/SingleRight/Fused/Delta.lean) proposes intermediate states. A block passes only when definitional equality holds in Lean's kernel. The checked block proofs compose to an equality for the original machine. Large rows can reference earlier rows by a named definition and a shifted XOR patch. A new module recovers the initial grid from the previous theorem's type. Each cumulative theorem starts at the same blank grid.

The rolling replay needs no saved external grid proposals. At most 983,040 completed rights occur in one module and at most 4,096 in one rolling equality check. A later module still imports every earlier dependency in its chain. Retain the full build cache when resuming.

The separate [onset lemmas](../TurmiteLean/Highways/SingleRight/Onset.lean) prove that a moving path period on blank gives full events at the same lag and drift. At any pair of translated sites the equality of their colours is invariant once positions translate. For a single-right rule a mismatched site can occur only on left departures throughout the pose tail and is visited at most n−2 times there.

## Measured cost

Each entry includes its part modules and final entrance theorem. CPU hours sum user and system times across processes. The storage columns total the retained `.olean` files, and the result of compressing each separately with Zstandard level 3. They exclude the toolchain, shared infrastructure, logs and previous proof objects.

| Method | Rights | Part modules | Build CPU h | Replay CPU h | Raw GiB | Zstd GiB |
|---|---:|---:|---:|---:|---:|---:|
| Existing scalar | 44,937,216 | 48 | 3.64 | 3.30 | 1.81 | 0.41 |
| Rolling | 385,062,656 | 398 | 23.74 | 21.47 | 4.53 | 1.65 |
| Total | 429,999,872 | 446 | 27.38 | 24.77 | 6.34 | 2.06 |

The largest measured resident set among these individual builds and replays was 2.18 GiB. The scalar cases used 291.8 build CPU seconds and 43.16 MB per million rights. The rolling cases used 221.9 seconds and 12.63 MB. The two groups differ in geometry and machine load. Those averages are planning data. They do not isolate the effect of the new checker.

The 35 low lengths still require 8,939,528,832 rights at the same entrances. At the observed rolling average that would require about 551 CPU hours for one pass and 105 GiB of uncompressed modules. The remaining lengths include considerably larger boards. The largest is n=23 with 942,338,304 rights. Budget separately for second-pass replay, slower wide boards and storage for retained dependencies.

## Reproduction and trust boundary

Use [the frozen source revision](https://github.com/lcww1/turmite-lean/tree/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd), Lean 4.34.1, Python 3.10 or newer, and C++17. Apply the source overlay at the repository root. Run under the appropriate research storage wrapper on the managed host. Use a fresh log directory on the first invocation.

```sh
lake build
python3 -B scripts/single_right_low/campaign.py 49 53 50 14 33 30 63 35 44 36 47 64 60 56 15 29 \
  --jobs 4 --memory-guard --verify --reduce --logs run-low-16
lake env lean scripts/single_right_low/Audit16.lean
```

Repeat the campaign command to resume. Lake checks the cached dependencies and the audit skips a previously successful module only when its source, compiled object and replay log still match the recorded hashes. Use `--jobs 1` for a single lane. The optional `--pause-file PATH` and `--stop-file PATH` controls take effect between modules. The memory guard defers new modules on elevated macOS pressure. Use `scripts/single_right_low/replay.py N --logs DIR` for an individual future length.

The standalone reduction is independent of rebuilding the previous large campaigns. Separate leanchecker invocations replayed 478 named modules, covering each of the 446 new transient parts, all individual conclusions, the new replay code, onset lemmas, control examples and reductions. Leanchecker replays declarations into their imported environment using Lean's kernel. It is a second pass through the same proof system.

The optional global composition also needs the previous `FiniteProgress` dependencies. With those already built, run

```sh
python3 -B scripts/single_right_low/combine.py 30 63 35 44 36 47 64 60 56 15 29
```

The integrated check compared all 894 previous project source files with the pinned revision and verified their recorded Lake source and object hashes against the historical cache under Lean 4.34.1. It reused 839 historical-only imported modules. The previous concluding module and the new combined theorem were rebuilt and replayed. The old long transient proofs were not rerun. The portable overlay excludes compiled objects. Its evidence directory records the timing, artifact digests, second-pass logs and axiom reports.


## Independent replay schedule for the last two lengths

For n15 and n29 a spare reader replayed complete modules from the sealed prefix while later modules were building. Once a full chain was built, two readers could check disjoint modules from opposite ends. The spare reader began a new check only when at least five unclaimed modules still separated the two targets. The standard reader confirmed the source, object and log hashes on reused receipts. The portable command checks one row per lane in serial module order. Both schedules use the same per-module verification and retain all dependencies.
