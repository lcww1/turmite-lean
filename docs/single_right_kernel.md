# From a blank tape to a counterexample in Lean

**[14 December update](single_right_finite.md)**. Lean now proves all three exceptional periods, the entire range from 690 onwards and 45 additional ordinary cases beyond the initial [classification report](single_right_classification.md). Excluding every additional exception still requires 608 finite cases. This page records an earlier stage.

12 December 2026 · Lean 4.34.1 · [Counterexample](../TurmiteLean/Highways/SingleRight/Blank65.lean) · [Audit source](../scripts/single_right_kernel/Audit.lean) · [Audit results](single_right_kernel_audit.txt)

**The formula 56n − 52 is false as a universal blank-start law.** At length 65 the literal rule L⁶³RL has least period **5,132**, with displacement (−2, 2). The proposed 3,588 is impossible at every starting time and for every displacement. This single counterexample settles the yes-or-no question.

The distinction between a finite seed and the actual blank orbit matters here. The [first family](single_right.md) still admits a 3,588-move highway at this length from a different seed. The formal theorem `Blank.no_first_entrance` rules out that family's entrance anywhere on the length-65 blank orbit, including in a translated or rotated frame.

## What Lean proves

All theorems below are relative to `TurmiteLean.Highways.SingleRight`. The walker starts at (0,0) facing north, with colour zero at every integer cell. At each departure it reads the old colour, turns right only at n−2, increments the colour modulo n and moves one cell. Positive x is east and positive y is north.

| Closed theorem | n | Completed rights | Sufficient move count | Least period | Signed drift |
|---|---:|---:|---:|---:|---|
| [Blank.length13](../TurmiteLean/Highways/SingleRight/Blank13.lean) | 13 | 17,920 | 250,768 | 676 | (2, −2) |
| [Blank.length65](../TurmiteLean/Highways/SingleRight/Blank65.lean) | 65 | 8,122,307 | 535,619,822 | 5,132 | (−2, 2) |
| [Blank.length76](../TurmiteLean/Highways/SingleRight/Blank76.lean) | 76 | 215,168 | 17,125,476 | 4,204 | (2, −2) |
| [Blank.length107](../TurmiteLean/Highways/SingleRight/Blank107.lean) | 107 | 478,208 | 52,993,599 | 5,940 | (−2, −2) |
| [Blank.length108](../TurmiteLean/Highways/SingleRight/Blank108.lean) | 108 | 478,208 | 53,489,275 | 5,996 | (−2, −2) |

The sufficient move counts identify a specific phase where the proof takes over. The earlier [first-onset records](single_right_blank_data/exception_onsets.csv) were verified by executable replay. Earliest onset is a separate question from least period.

The central statement is

```lean
theorem length65 :
    Highway (fun i => orbit (word 63) (535619822+i)) 5132 (-2,2)
```

Here `word 63` denotes 63 left symbols followed by R and L. The [definition of Highway](../TurmiteLean/Highways/SingleRight/Period.lean) includes translated positions, identical incoming headings and old symbols forever. It excludes a smaller positive period even for positions alone beginning at any later time.

* `Blank.recorded65` discharges the earlier physical observation hypothesis `Compression.Ledger.row65.Recorded` from the blank tape.
* `Blank.no3588` quantifies over arbitrary times and displacements.
* `Blank.not_universal_path` refutes the universal formula even as a possibly nonminimal translation of positions.
* `Blank.not_universal` refutes the proposed least-period law for all n ≥ 7 by the length-65 counterexample.

None of these conclusions requires an external simulation, a reachability hypothesis or trusted native evaluation. The axiom audit of the closed theorems reports only `propext`, `Classical.choice` and `Quot.sound` or a subset.

## How the computation becomes a proof

1. [KernelMachine](../TurmiteLean/Highways/SingleRight/KernelMachine.lean) stores the two rows of the current unit square between two stacks of further rows. Unrepresented rows are zero. A base-4096 digit encodes the number of left turns remaining at that cell, XORed with n−2, so the initial tape is represented exactly by zeros. The computation rejects movement beyond the left margin. There is no wraparound.
2. [PackedRows](../TurmiteLean/Highways/SingleRight/PackedRows.lean) proves the digit arithmetic and that each two-cell update preserves every other column. [Sweep](../TurmiteLean/Highways/SingleRight/Sweep.lean) proves that the smallest of the four distances allows that many complete left circuits. The remaining zero to three left moves select the first right in physical order. Ties, zero laps and modular wrap are covered.
3. [GridSound](../TurmiteLean/Highways/SingleRight/GridSound.lean) proves the shift of the two focused rows preserves all other tape cells. Its replay theorem identifies the decoded state with the [literal blank orbit](../TurmiteLean/Highways/WordWalker.lean) at the physical clock. The last partial block stops immediately before a right turn.
4. [KernelChunks](../TurmiteLean/Highways/SingleRight/KernelChunks.lean) computes candidate checkpoint numerals and submits an ordinary reflexivity proof for each block of up to 2,048 right turns. The kernel must reduce the specified iteration to the exact proposed grid. The five [length-65 parts](../TurmiteLean/Highways/SingleRight/Replay/) can be generated independently. The joining proof identifies each proposed starting grid with the preceding proved endpoint, including both stacks, coordinates, heading, clock and guard. Only the first grid comes directly from the blank definition.
5. [Observe](../TurmiteLean/Highways/SingleRight/Observe.lean) proves a finite strip covers the relevant cells. Outside it, the stack lengths force every remaining forward cell to be blank. The kernel compares the absolute time, position, heading and all required old colours. The earlier propagation and leastness proofs then apply for infinitely many future steps.

The 12-bit digits require n ≤ 4,096 in this implementation. This suffices for the full finite sweep. The mathematical definitions of the walker and highway are unchanged. Golly's validated bridge covers lengths through eight, so none of these longer cases uses Golly.

## Scope still open

The [computer-assisted classification](single_right_blank.md) predicts exactly three exceptions, at 65, 143 and 283. The full classification still depends on external evidence. The five closed cases leave 678 other finite lengths and the affine calculation for every n ≥ 690. In particular neither of the two larger exceptional transients is discharged here. Proving that **65 is first** would also require the smaller cases. The unconditional refutation needs none of these further claims.

The remaining finite rows alone contain 164,288,037,483 right turns. At the observed cost of checking the current scalar reduction, checking the entire table would require years of single-core work. The compact representation reduces the proof-generation cost substantially compared with stepping every physical move. A faster method is still needed for a practical full classification.

## Reproduction

The portable archive contains source and pinned dependencies. Use Lean 4.34.1 and Lake from the project root. No atlas download is required. The default portable build targets length 13. In either repository the following commands select the checks explicitly.

```sh
sh scripts/single_right_kernel/check.sh small
sh scripts/single_right_kernel/check.sh counterexample
sh scripts/single_right_kernel/check.sh all
```

The first command checks the short proof and replays it with `leanchecker`. The second builds the length-65 parts serially to reduce peak memory, joins them and audits the negative theorem. The third includes all five rows. Cached modules are reused. To have Lake schedule the five length-65 parts concurrently, run the explicit target below before the second command.

```sh
lake build TurmiteLean.Highways.SingleRight.Blank65
```

In the M2 build, the five parallel length-65 segments finished in 807 to 934 seconds each under mixed load. Their generated Lean object files total about 316 MiB. The archive carries only the sources. Internal helper names keep large intermediate states out of the theorem suggestion index. Every submitted equality is checked by the kernel.

The ordinary build checked all checkpoint declarations. A separate `leanchecker` pass covered the six general machine modules, the short length-13 checkpoint module and the final theorem modules for all five cases. A second complete kernel traversal of all new proof modules, including every generated checkpoint, is available after the full build. It incurs substantial additional runtime.

```sh
sh scripts/single_right_kernel/check.sh replay
```

[The optional generator](../scripts/single_right_kernel/emit_case.py) produces proof requests for a chosen row of the earlier ledger. It reads the proposed entrance from source and generates Lean statements. A mismatched clock, insufficient margin, uncovered forward region or incorrect colour prevents acceptance. For a small two-part example, use a new output path.

```sh
python3 -B scripts/single_right_kernel/emit_case.py 13 .lake/case13 --parts 2 --offset 40 --span 10
sh scripts/single_right_kernel/check_case.sh .lake/case13
```

The example was checked with both parts joined. Increasing the recorded time by one caused the endpoint test to fail. In separate negative controls Lean rejected a join with one skipped right turn and the kernel rejected a generated checkpoint whose clock was increased by one. Long generated cases can require very large proof objects and substantial computation. Inspect the right counts in [entrances.csv](single_right_blank_data/entrances.csv) before planning a run.
