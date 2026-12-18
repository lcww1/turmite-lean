# Blank starts for a single penultimate R

**[14 December update](single_right_finite.md)**. Lean now proves all three exceptional periods, the entire range from 690 onwards and 45 additional ordinary cases beyond the initial [classification report](single_right_classification.md). Excluding every additional exception still requires 608 finite cases. This page records an earlier stage.

12 December 2026 · Lean 4.34.1 · [Seeded result](single_right.md) · [Formal statements](../TurmiteLean/Highways/SingleRight/Ledger.lean) · [Reproduction](#reproduction)

**[Kernel verification update](single_right_kernel.md)**. The length-65 counterexample and four positive examples now have unconditional proofs. This earlier report describes the broader computer-assisted classification. Its statements about the external replay boundary refer to that classification.

**The proposed universal law fails first at length 65.** From blank, the literal word L⁶³RL has least period 5,132. The proposed 3,588 cannot be a translation period at any later onset. The computer-assisted classification for all integer lengths n ≥ 7 is

| Length n | Least eventual translation period | Right turns per period | Complete left squares |
|---|---:|---:|---:|
| 65, 143, 283 | 80n − 68 | 58 | 20n − 40 |
| Every other n ≥ 7 | 56n − 52 | 42 | 14n − 30 |

The two inputs to the classification are a finite sweep through 689 and a single symbolic replay covering **all** lengths from 690 onwards. The cutoff is sufficient for that replay. The last exception is 283, so the first formula from the [atlas](https://github.com/lcww1/turmite-highway-atlas/blob/v1.8.0/METHODS.md#one-right-turn-in-the-rule) holds throughout n ≥ 284.

**Verification boundary.** Lean's kernel proves both propagation and leastness arguments, checks all 683 recorded colour lists and their proposed periods and drifts, and proves the reduction of the infinite range to finite evidence. The measurements of the blank orbits and the long sequence of symbolic steps were computed externally. The final theorem has those hypotheses. An unconditional kernel proof of blank reachability remains outstanding.

## The three exceptions

Start at (0,0) facing north, with old colour zero everywhere. For length n the right turn is at old colour m = n − 2 alone. Read, turn, increment modulo n, then move. The positive axes point east and north. Time is the number of completed moves. A path repeats by translation of position, a pose adds the incoming heading, and a full event adds the old colour. The least period here rules out a shorter positional translation even if its proposed starting time is later.

| n and full trace | 56n − 52 | Least period | Drift | Path onset | Pose onset | Full event onset |
|---:|---:|---:|---|---:|---:|---:|
| [65](single_right_blank_data/65.csv) | 3,588 | 5,132 | (−2, 2) | 535,616,186 | 535,616,187 | 535,618,062 |
| [143](single_right_blank_data/143.csv) | 7,956 | 11,372 | (2, −2) | 12,884,999,570 | 12,884,999,571 | 12,885,006,365 |
| [283](single_right_blank_data/283.csv) | 15,796 | 22,572 | (−2, −2) | 52,119,433,745 | 52,119,433,746 | 52,119,433,750 |

[Onset evidence](single_right_blank_data/exception_onsets.csv) gives the three witness times and exact phase-zero states. The traces contain one row per departure beginning at the first full event. Headings 0, 1, 2, 3 mean north, east, south, west. The certified entrance phases in those traces are 1,760, 2,847 and 5,639 respectively.

[The literal replay](../scripts/single_right_blank/replay.cpp) runs every move independently from zero. At a witness time it records one period and requires the same incoming heading and a nonzero displacement D. For every departure cell z in that period and every j ≥ 0, it checks that the starting tape at z + jD equals the ending tape at z + (j+1)D. Beyond the guarded array both tapes are blank. This condition propagates by induction since each translated block makes the same writes. It also checks that the direction word has no smaller cyclic period. A shift symmetry would imply symmetry by the greatest common divisor with the period, so proper divisors suffice.

To recover the three onsets the program reverses states one period apart. The incoming heading identifies the preceding cell. Decrementing its symbol recovers the old turn and therefore the preceding heading. For each observable the last mismatch fixes its earliest onset. The program repeats the forward-ray check at full-event onset. The onset values are computational results.

## Why a different period appears

The [original block](single_right.md) has 21 right turns. At the three exceptional entrances we find a [second block](../TurmiteLean/Highways/SingleRight/SecondPattern.lean) with 29. Start in local coordinates facing east at the first of three consecutive rights. The counts of left turns after successive rights in this block are

```text
0, 0, 1, 2, 8, 4, 4(m−1), 4(m−1), 2, 4(a+2), 4a+2, 2, 8,
4(b+1), 4b, 4(m−1), 1, 8, 2, 1, 4m, 4c, 4c, 1, 4(m−1)+2,
4(m−1), 0, 1, 4m.
```

One block translates the head by local (1,1) and replaces (a,b,c) by (A,B,C). The [physical execution proof](../TurmiteLean/Highways/SingleRight/SecondCertificate.lean) checks the square laps, residual moves, reads and writes. The admissible splits and the time in physical moves satisfy

```text
a + A = n − 5       b + B = n − 4       c + C = n − 2
T(a,b,c) = 28m + 8(a+b+c) + 66
T(a,b,c) + T(A,B,C) = 92 + 4(20n − 40) = 80n − 68.
```

Each block has 46 moves outside the complete square circuits. Two blocks restore the same entrance data two cells along each local axis. The [propagation proof](../TurmiteLean/Highways/SingleRight/SecondHighway.lean) permits arbitrary earlier paint outside the forward region. A shorter positional period would have to be exactly half by the horizontal speed. Equal halves would each have 29 rights, so the gap counts would force the two triples to agree. The first two sums are consecutive and cannot both be even. Thus this second family always has the full two-block least period. Lean also proves unconditionally that a finite seed for it exists at every n ≥ 5.

## How all lengths are covered

### 7 through 689

The [entrance table](single_right_blank_data/entrances.csv) gives one **sufficient** time per length, a count of completed right turns, the absolute head, the two triples and the signed drift. These times are generally later than onset. The table covers 64,961,849,024,577 physical moves to the recorded entrances, or 164,297,349,294 completed rights. Every first-family row has unequal triples. No balanced first-family entrance occurs among the recorded rows.

An initial search skipped full left squares using colours, representing the final symbol as −1. A [separate verifier](../scripts/single_right_blank/verify.cpp) reproduces the entries from blank using distances to a right turn. At a corner of rank j = 0,1,2,3 in left-turn order with d left departures remaining, the next right there would occur after 4d+j left moves. The minimum gives the first such departure. Subtract the visits to each of the four corners and reset the winning counter after the right. All array boundaries are guarded. The last right at the entrance is still pending.

The verifier checks the physical clock, coordinates and heading, then emits [all nonzero cells](single_right_blank_data/projections.txt) with local x ≥ −5 and −6 ≤ y−x ≤ 6. Each line starts with n followed by triples x, y, colour. This region contains both protected regions, including the part arbitrarily far ahead. The local north direction is one clockwise quarter turn from the incoming heading for a 21-right block and one anticlockwise quarter turn for a 29-right block.

[CheckProjections.lean](../scripts/single_right_blank/CheckProjections.lean) validates all 683 projections. An additional cell at local (100,100) in the first row failed the check as expected. [The ledger generator](../scripts/single_right_blank/ledger.py) extracts the ordered patch colours from those same projections and rejects any extra paint inside the protected region. Lean checks those literal lists with ordinary kernel reduction. Each measurement hypothesis requires the specified pose, those old colours and zero elsewhere in the protected region at the exact blank time. It makes no claim about later motion.

### 690 and above

Write n = 690+k with k any natural number. For colour c ≤ m the distance to the next right is m−c. The last colour m+1 has distance m+1, since its left departure wraps to zero. Blank therefore starts at distance 688+k and a right resets the distance to 689+k.

[The symbolic replay](../scripts/single_right_blank/symbolic.cpp) stores affine distances b+s·k. When the four left corners form a square, choose the first minimum constant term. Its slope must also be at most each of the four slopes. Subtract this common number of laps from all four counters, check each residual left is legal, and require the right counter to be identically zero. A failure of any check aborts the argument. The winning corner is thereby valid simultaneously for every k, including ties. The clock accumulates four moves per lap and one per residual step.

After 68,214,400 completed rights the next right is at (−486,−9), facing east. The [replay receipt](single_right_blank_data/symbolic.receipt) gives the sufficient clock

```text
t = 47,448,890,655 + 68,768,320 k.
```

Local north points south. The first-family split is (2,0,n−6) followed by (n−4,n−4,0). The drift is (−2,−2). Lean proves that the target **distances** are affine at every cell. Equality of the two affine distances at k = 0 and 1 implies equality for every k. This final comparison works because the entire preceding trajectory already passed the uniform guards. Two ordinary numerical simulations would be insufficient.

A separate [compiled Lean program](../scripts/single_right_blank/CheckBlank.lean) packs the coefficients into natural numbers, takes separate minima, and checks the resulting physical tape using the Lean entrance tests. It reproduced [the three exceptions and the symbolic run](single_right_blank_data/lean-results.txt). The validated Golly bridge covers rule lengths up to eight. The [earlier Golly checks](single_right.md#empirical-checks-and-provenance) concern short seeds only.

## Formal scope

All names below are relative to `TurmiteLean.Highways.SingleRight`. The project uses the existing [WordWalker](../TurmiteLean/Highways/WordWalker.lean) and the literal unrotated word. The distinct LLRR reconstruction project is unaffected.

| Kernel-checked declaration | Conclusion and required inputs |
|---|---|
| `Second.finite_seed`, `Second.least_period` | Finite seed for n ≥ 5, and least period from any matching second entrance. |
| [`Compression.Reached.sound`](../TurmiteLean/Highways/SingleRight/Compression.lean) | A derivation of the local compressed moves from blank gives the literal orbit for every k. |
| [`Compression.all_entries`, `Compression.tail`](../TurmiteLean/Highways/SingleRight/Tail.lean) | One guarded derivation with the specified clock and entrance checks at 0 and 1 suffices for all n ≥ 690. |
| [`Compression.classification`](../TurmiteLean/Highways/SingleRight/Classification.lean) | Reduces the result to a table of reachable states and the single symbolic certificate. |
| [`Compression.Reading.sound`](../TurmiteLean/Highways/SingleRight/Measurements.lean) | A successful reading test and observation of those colours imply the claimed highway at that time and drift. |
| [`Compression.Ledger.checked`](../TurmiteLean/Highways/SingleRight/Ledger.lean) | Unconditional check of all 683 supplied readings for contiguous coverage, colour patterns, splits, heading, period and drift. |
| `Compression.Ledger.refutation` | The single measured length-65 observation excludes every eventual translation with lag 3,588. |
| `Compression.Ledger.classification` | Given the physical observations and `TailCertificate`, every n ≥ 7 has the stated least period. |

The executable runs supply external evidence for `∀ w ∈ readings, w.Recorded` and `TailCertificate`. No axiom asserts either input. Kernel replay passed for all 15 SingleRight modules. The [audit](../scripts/single_right_blank/Audit.lean) reports only Lean's standard `propext`, `Classical.choice` and `Quot.sound`, or a subset.

## Reproduction

Run from the project root with Lean 4.34.1, Lake, a C++17 compiler and Python 3. The portable bundle includes the required dependency sources from repository base `757cc56e45ef3dccad6243ed64e2ae40917d91c4`. Each command creates a fresh output directory under `.lake`.

```sh
sh scripts/single_right_blank/reproduce.sh quick
sh scripts/single_right_blank/reproduce.sh native
sh scripts/single_right_blank/reproduce.sh finite
sh scripts/single_right_blank/reproduce.sh literal
```

* **quick** regenerates and compares the Lean ledger, builds the proofs, audits the declarations, replays the kernel, validates every saved projection, checks the unbounded symbolic run and reproduces length 65 from blank by two methods.
* **native** builds the independent Lean replay executable. This Lake executable target is included in the portable bundle.
* **finite** reruns the entire 7–689 sweep serially and compares its projections byte for byte. This is the longest check. The verifier also accepts an inclusive subrange as its two arguments.
* **literal** replays the three exceptional trajectories one physical move at a time and compares all traces and onset records. The three runs total over 65 billion moves.

The original repository uses `lake build TurmiteLean.Highways.SingleRight.Ledger` to select the new proof explicitly. The portable bundle also includes it in the default build.
