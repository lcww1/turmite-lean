# Five short walks without a highway

A highway would have a positive period P and a fixed nonzero displacement v with p(t + P) = p(t) + v for every sufficiently large t. Here p(t) is the cell after exactly t physical moves. Start at (0, 0) facing north on the zero lattice. Turn on the old colour, increment it modulo the word length, then step. East and north are positive.

The following exact samples hold for every natural number j. They specify a coordinate at a clock and make no minimality or first-arrival claim.

| Literal | Physical clock | Coordinate | Proof from blank |
|---|---|---|---|
| [LLLLLRLL](squares/A.lean) | 11,882 + j(2,780 + 192j) | y = 15 + 2j | Lean |
| [LLLLRLLL](squares/B.lean) | 13,974 + j(2,676 + 160j) | y = 17 + 2j | Lean |
| [LRRRLLLR](squares/C.lean) | 448,386 + j(1,114 + 8j) | y = 69 + j | Lean |
| [LLRRLRLL](west/Conclusion.lean) | 6,572,617 + j(2,536 + 32j) | x = −167 − 2j | Lean |
| [LRLRRR](sweeper/Exclusion.lean) | 12,676,478,447 + j(10,630 + 108j) | x = 1,870 + 9j | External entrance, Lean continuation |

**Why these clocks exclude translation.** Take three late samples with indices j, j + P, j + 2P. Their clocks differ by multiples of P. A translating path must gain the same coordinate increment per period. The two gaps span different numbers of periods, yet the coordinate changes by the same nonzero amount over each gap. That is impossible even if the proposed drift in the sampled coordinate is zero. See [quadratic](squares/Pumping.lean), [the strip argument](west/West.lean) and [the sweeper argument](sweeper/Exclusion.lean).

## Check the proofs

Run these commands from `studies/short-exclusions` with elan, Python 3 and a C++17 compiler. The squares and strip use Lean 4.34.1. The sweeper uses McNamara’s Lean 4.35.0 project. The [square](squares/axioms.txt), [west](west/axioms.txt) and [sweeper](sweeper/axioms.txt) axiom reports record only standard Lean axioms. The generator programs propose data. The four proofs from blank verify their steps in the kernel, with no native decision oracle. No independent kernel audit is claimed.

```sh
(cd squares && LEAN_NUM_THREADS=2 lake build && lake env lean Results.lean)
python3 -B west/check.py --jobs 2
python3 -B sweeper/check.py
```

### Three square circuits

The [Field Atlas square study](https://github.com/lcww1/turmite-field-atlas/tree/e5c1cdc1e8bb6b20c71a4b86edc1cf9a3ac46925/data/short-sweep/eight-trillion/squares) supplied the strip geometry, reference circuit and dependency checks. Here [Palette](squares/Palette.lean) projects unbounded departure counts onto the physical cyclic colours. [Packed](squares/Packed.lean) checks the finite prefix in a guarded panel with one byte per count and rejects carry. A circuit has fixed pieces and extensible side passes. The certificate verifies the reads used in the following circuit and transports the reference run across inserted copies. [Pumping](squares/Pumping.lean) sums the linear durations and applies the coordinate argument.

The declarations are `StripMotion.<word>.no_highway`. For a short build run `lake build A` in `squares`. The largest entrance is split among `CStates` and twenty `CStep` modules. The `packed%` elaborator constructs numeral literals. Every adjacent pair of states must pass the kernel check. To reproduce these source files, run `python3 -B generate.py ABC` followed by `python3 -B partition.py` in a disposable copy of `squares`.

### A strip advancing west

[West](west/West.lean) uses the [existing strip checker](../coverage/TurmiteLean/Highways/GrowingStrips/) in coordinates (y, −x). At the cut the head is (−167, 150) facing west. The tape describes the entire half-plane x ≤ −159. The script inserts a two-row block and moves the cut west by two. The first stage takes 2,568 moves, then each stage takes 64 more. `West.no_highway` assumes this entrance.

[Fast](west/Fast.lean) and [Verified](west/Verified.lean) connect a guarded 315 × 320 three-bit panel to the physical [WordWalker](../coverage/TurmiteLean/Highways/WordWalker.lean) on the infinite grid. [Bridge](west/Bridge.lean) checks every panel cell in the cut and proves all remaining cells there are zero. The [driver](west/check.py) stages sources in temporary storage. It generates 3,210 consecutive intervals of at most 2,048 moves and checks 161 groups. The first tape is blank. The joined endpoint supplies the premise, so `TurmiteLean.Highways.GrowingStrips.West.from_blank` in [Conclusion](west/Conclusion.lean) has no entrance assumption. Use `--jobs 1` to reduce memory use. The optional `--strip-only` stops before proving the long entrance.

### A column sweeper

[T. S. McNamara’s original study](https://github.com/lcww1/turmite-autoresearch/tree/9f933d66bcbdf405a81095a7c95a655773cf95b4/experiments/archive/2026-10-rlrlll-macro-transition) supplies `Sweeper.forever` for the reflected rule `RLRLLL`. [The driver](sweeper/check.py) retrieves the [pinned files](sweeper/sweeper.sha256) and checks each digest before building. Pass `--fork /path/to/turmite-autoresearch` to use a local checkout. [Windows](sweeper/Windows.lean) exports model data for the external comparison. [Exclusion](sweeper/Exclusion.lean) proves the mirror map on every move, sums triples of cycles and derives `Sweeper.blank_if_entry`.

**External hypothesis.** At move 12,676,478,447 the blank walk must face east at (1,870, 1,057) and match `Good (−1870) (−1077) (initQ 2 107).g` on the full constrained half-plane. The [Field Atlas replays](https://github.com/lcww1/turmite-field-atlas/tree/main/data/short-sweep/exclusions) supply this hypothesis. The model window export and the finite comparison remain outside the kernel. Supply that directory via `--windows` to compare both exported windows byte for byte.

The [open-problem register](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-01) preserves the original cohort. The Highway Atlas counts longer exact repetitions separately using equality of the turn at every departure number.
