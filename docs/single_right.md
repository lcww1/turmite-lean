# A period law for one penultimate R

**[14 December update](single_right_finite.md)**. Lean now proves all three exceptional periods, the entire range from 690 onwards and 45 additional ordinary cases beyond the initial [classification report](single_right_classification.md). Excluding every additional exception still requires 608 finite cases. This page records an earlier stage.

12 December 2026 · Lean 4.34.1 · [Theorem statements](../TurmiteLean/Highways/SingleRight/Theorem.lean)

**For every length n ≥ 6, the literal rule Lⁿ⁻²RL admits a finite seed whose highway has least period 56n − 52 and drift (2, 2).** At every even length ≥ 6 a different finite seed has least period 28n − 26 and drift (1, 1). The proof also covers rotations and translations of the entrance, and arbitrary earlier debris outside the forward region.

The [kernel-verified counterexample](single_right_kernel.md) settles the universal blank-start question at length 65. The [computer-assisted classification](single_right_blank.md) finds further exceptions at lengths 143 and 283. This earlier seeded theorem remains valid, including at those lengths. The extra length 6 here concerns a finite seed only.

## How the two blocks work

Write m = n − 2, so only old colour m turns right. Use the first R at the start of a cyclic gap pattern 0, 5, 1, 1. The local head starts at (0, 0) facing west. Each block contains 21 rights. Count the left turns after each right, stopping before the next right. The full list of gap lengths is

```text
0, 5, 1, 1, 4m, 4a, 4a, 1, 2, 8, 4, 4(m−1), 4(m−1),
2, 4m+1, 6, 0, 4(b+1), 4b, 4(c+1)+2, 4c.
```

Choose nonnegative integers a, b, c with a ≤ n−2, b ≤ n−4 and c ≤ n−6. The head advances by (1, 1) in a block and resumes facing west. The tape at that point prescribes the next three counts

```text
A = n−2−a,    B = n−4−b,    C = n−6−c.
```

Applying this operation twice restores the original counts. The [initial paint](../TurmiteLean/Highways/SingleRight/Pattern.lean) gives exact old colours, including a modular predecessor when a count vanishes. [Symbolic execution](../TurmiteLean/Highways/SingleRight/Certificate.lean) proves the change of counts through the physical writes. In particular, the proof permits zero laps and checks the left turn from the last symbol back to zero.

Each left run of length g contains ⌊g/4⌋ complete squares. After counting them the remaining moves number 34 per block. Lean proves the following identities from the actual gap list.

```text
Q(a,b,c) = 4m + 2(a+b+c) + 5
Q(a,b,c) + Q(A,B,C) = 14n − 30
P = 68 + 4(14n − 30) = 56n − 52
```

This explains the fourteen extra squares per additional letter across two blocks. The two blocks may have different durations.

## Why this gives the least period

The path shifts by two cells horizontally, with either sign, in P steps. If a later tail were to shift by an integer x horizontally in q steps, comparing the positions after Pq steps forces P|x| = 2q. The only possibility with 0 < q < P is q = P/2. A periodic path forces equal unit edges and hence equal turns. The turn word would be two identical halves, each with 21 right turns. The second half must begin at right number 22. Decoding its gaps proves (a,b,c) = (A,B,C).

That equality requires even n. In this balanced case a single block restores the entrance with horizontal displacement of magnitude one, so no smaller positive period is possible. This proves leastness even against a hypothetical later onset and an arbitrary competing displacement.

For `LLLLLLLLLLRL`, the atlas gives (0,7,5) followed by (10,1,1). **Both blocks take 310 moves**, yet they have different turns, so the least period is 620. A different seed with (5,4,3) repeated has least period 310. At length 17 the explicit seeded example has least period 900. None of these seeded alternatives changes the atlas blank-start measurements.

## Applying the theorem to a snapshot

All formal results are in `TurmiteLean.Highways.SingleRight`. The walker is the existing [WordWalker](../TurmiteLean/Highways/WordWalker.lean) on integer coordinates. It reads the old colour, turns according to the literal word, increments modulo n, and moves one cell. Positive x is east and positive y is north.

1. Choose a physical frame with a base cell and compass image of local north. Check the head and incoming heading at the chosen departure. The local heading is west.
2. Compare the 38 cells of `patch` with `seed d`. In local coordinates `Front` has −4 ≤ y−x ≤ 6 and either x ≥ 0, y ≥ 0 together, or x = −1, y ≥ 4. All other cells of this region must be zero. Earlier paint outside it is irrelevant.
3. Supply a complete cover of the snapshot's nonzero cells. `checkEntry_iff` proves that the finite Boolean test over the patch and that cover is equivalent to the entrance hypothesis. An omitted nonzero cell ahead could invalidate the result. The departure list through the preceding move is a proved cover for blank replays. A complete sparse snapshot is usually much smaller.
4. Use `least_period` if the two triples differ, or `half_period` if they agree. The blank-orbit corollaries additionally require the entrance to belong to that exact blank trajectory.

| Formal result | Inputs and conclusion |
| --- | --- |
| `execute`, `propagate`, `follow_forever` | A split satisfying the three sum equations gives a physical block. A matching entrance suffices for its translated continuation forever. |
| `total_circuits`, `period_eq` | The two-block square count and physical duration hold for every split. |
| `period`, `least_period`, `half_period` | Every matching entrance repeats position, heading and old colour after two blocks. The two least-period cases cover all splits. |
| `finite_seed`, `balanced_seed` | Constructive witnesses with valid symbols supported inside the patch. The first needs only n ≥ 6. The second also needs n even. |
| `from_blank`, `checked_blank` | Given a matching unbalanced entrance at time t, the literal blank trajectory from t has the proposed least period. |
| `twelve_period` | The explicit length-12 seed has least period 620. |

## Empirical checks and provenance

The [v1.8.0 atlas method](https://github.com/lcww1/turmite-highway-atlas/blob/v1.8.0/METHODS.md#one-right-turn-in-the-rule) gives the geometric observation. Its [physical traces](https://github.com/lcww1/turmite-highway-atlas/tree/v1.8.0/data/traces) provided the comparison data. The Lean proofs depend on neither the CSV files nor an experimental conjecture. This is a separate highway problem from the LLRR Truchet reconstruction manuscript.

The following anchors use zero-based phases from each full-event CSV. [CheckAtlas.lean](../scripts/single_right/CheckAtlas.lean) records the physical coordinates, fixed compass orientations and signed drifts. Wrapping past the last CSV row advances by the signed drift. All 5,920 departure rows matched in position, incoming heading and old colour, plus the ten translated endpoints. This cross-check does not replay the blank transients.

| n | Phase | (a,b,c) | (A,B,C) | Period |
|---:|---:|---|---|---:|
| 7 | 17 | (4,1,0) | (1,2,1) | 340 |
| 8 | 126 | (0,0,2) | (6,4,0) | 396 |
| 9 | 10 | (7,1,3) | (0,4,0) | 452 |
| 10 | 118 | (8,6,4) | (0,0,0) | 508 |
| 11 | 2 | (0,7,2) | (9,0,3) | 564 |
| 12 | 1 | (0,7,5) | (10,1,1) | 620 |
| 13 | 162 | (1,8,7) | (10,1,0) | 676 |
| 14 | 2 | (1,1,0) | (11,9,8) | 732 |
| 15 | 2 | (13,8,8) | (0,3,1) | 788 |
| 16 | 2 | (14,0,0) | (0,12,10) | 844 |

The [eight-letter Golly crop](https://github.com/lcww1/turmite-highway-atlas/blob/v1.8.0/data/single-right/golly-seed.json), treated as a finite seed, passed `checkEntry` after 297 steps at (−1008, 913), facing east. The check rejected a control with one extra nonzero cell at local (100, 100). The crop cannot establish the contents of the original tape beyond its boundary.

On the M2, native Golly 5.0 RuleLoader and the pinned TurmiteCore CPU bridge matched Lean on the full head and all nonzero cells for three finite seeds. The seven- and eight-letter atlas splits reached (2, 2) west at steps 340 and 396. The balanced eight-letter split reached (1, 1) west at step 198. Endpoint-only Golly history was not measured. The bridge was used only within its supported lengths.

## Reproduction

The project uses Lean 4.34.1 and its standard library. The original Lean repository base was `757cc56e45ef3dccad6243ed64e2ae40917d91c4`. In the full project, select the new module explicitly. The portable source package also imports it as the default library target.

```sh
lake build TurmiteLean.Highways.SingleRight.Theorem
lake build
lake env lean scripts/single_right/Audit.lean
lake env leanchecker --verbose TurmiteLean.Highways.SingleRight
```

The seven modules passed kernel replay. The audited declarations use only Lean's standard `propext`, `Classical.choice` and `Quot.sound`, or a subset. The audit includes examples at lengths 8, 12 and 17.

For the optional comparisons, set `ATLAS` to an extracted atlas v1.8.0 directory. The last command also requires the local macOS Golly bridge and its built CPU adapter. It writes to a fresh temporary directory.

```sh
lake env lean --run scripts/single_right/CheckAtlas.lean "$ATLAS/data/traces"
lake env lean --run scripts/single_right/CheckAtlas.lean --crop "$ATLAS/data/single-right/golly-seed.json"
python3 -B scripts/single_right/check_golly.py "$HOME/Claude/Turmite Golly"
```
