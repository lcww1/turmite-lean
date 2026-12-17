# Three turmite dynamics proofs in Lean

**[Memory, expansion and five new blank-start proofs · 17 December 2026](studies/short-sweep/decisions/)** · A finite-memory criterion for highways, a conditional quadratic LLRR clock, a local return loop and a reduction to 26 lengths below 65.

**[16 December sweep results](studies/short-sweep/advance/)** · Blank triangle and exact length-9 onset, diagonal period families, 571 remaining single-right cases and the LLRR counterexamples.

[**Short-sweep proof guide**](studies/short-sweep/) · Exponentially many prepared highways, two expanding squares from blank and a late 1,580-move highway. [Single-right ledger across both branches](studies/short-sweep/classification/)

**[Follow-up proofs from the short-rule sweep](studies/eight-trillion/)** · Two expanding squares from blank, a cubic entrance law, long waits on 52 cells and an unbounded sequence of least highway periods from finite colourings.

This branch gives reproducible examples of a translating highway, an expanding square and a recurrent walk. It also contains a checker for changes to a highway’s initial colours and a bound on how often a recurrent walk can visit footprint corners during a plateau. The proofs use Lean 4.34.1 and its standard library. [Project overview](https://github.com/lcww1/turmite-lean#readme)

## Copying strips in four expanding squares

[The shared geometry](docs/ExpandingStrips.md) proves composition, outward movement and a unique exterior source for each expanded cell. The six-, eight-, eleven- and twelve-letter plans permit different cuts on opposite sides. The [Field Atlas](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/two-trillion/#square) gives the separate dynamical checks and their scope.

## Reproduce the three behaviours

All targets in the table use source revision `d3072aebb635223d27c3040cb5496767c94de14c`. Each starts with one north-facing head at the origin of an infinite square lattice. The colour field is initially zero everywhere except for the explicitly named seed edits. A move reads the current colour, turns, advances that colour modulo the literal word length and steps to a neighbour.

| Behaviour and rule | Build target | Theorem and observable |
| --- | --- | --- |
| Translating highway, `LLRLLR` | `TurmiteLean.Highways.FiniteSeedExamples` | `LLRLLR.blank_highway` gives position, heading and read colour every 18 moves from move 55, displaced by (−1, −1). `FiniteSeedEdits.Examples.colour_one_preserves` and `colour_two_first_difference` compare the physical poses of seeded walks with the blank walk. [Highway](TurmiteLean/Highways/LLRLLR.lean) · [Seed results](TurmiteLean/Highways/FiniteSeedExamples.lean) |
| Expanding square, `LRLLLRRLRLL` | `TurmiteLean.Highways.LRLLLRRLRLL` | Instantiate `LRLLLRRLRLL.checkpoints` with the literal rule and `literal_agrees`. At the two stage-`n` clocks the head reaches (−3−2n, 5+2n) and (5+2n, −7−2n). `literal_no_highway` excludes an eventual fixed nonzero translation. The fifteen source files imported for this example are byte-for-byte copies from research revision `fd58228090c1591aeea5413a17de0194c9d51605`. [Square proof](TurmiteLean/Highways/LRLLLRRLRLL.lean) |
| Recurrent walk, `LLRR` | `TurmiteLean.Parity.PlateauCornerBudget` | `Parity.blank_returns` accounts for every north-facing return to the origin and identifies the crossing history modulo two. `Parity.PlateauCornerBudget.balance` gives the interval identity below for two such returns with identical visited sets. [Returns](TurmiteLean/Parity/History.lean) · [Plateau proof](TurmiteLean/Parity/PlateauCornerBudget.lean) |

The highway and square declarations are under `TurmiteLean.Highways`, and the parity declarations are under `TurmiteLean`. With Git and elan installed, these commands check the three targets from their pinned sources.

```sh
git clone --branch lean/finite-seed-edits https://github.com/lcww1/turmite-lean.git
cd turmite-lean
git switch --detach d3072aebb635223d27c3040cb5496767c94de14c
lake build TurmiteLean.Highways.FiniteSeedExamples TurmiteLean.Highways.LRLLLRRLRLL TurmiteLean.Parity.PlateauCornerBudget
```

## Decide the effect of finite seed edits

Supply a finite list of coordinates and initial colours. `firstDivergence` returns `none` when the position and incoming heading agree at every move, or `some m` when the first different pose occurs after exactly `m` moves. Colours are interpreted modulo the word length and the first entry at a repeated coordinate takes precedence. The head can read different colours while making identical turns.

```lean
import TurmiteLean.Highways.FiniteSeedExamples

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.FiniteSeedEdits

#eval firstDivergence (ofPrefix LLRLLR.checked []) [((-1,-2),1)]  -- none
#eval firstDivergence (ofPrefix LLRLLR.checked []) [((-1,-2),2)]  -- some 70
```

If two paths have agreed up to a read, each edited cell retains its initial colour offset modulo the word length. Its first differing turn produces the first differing next pose. The checker examines the finite transient and intersects each edited site with the translated copies of each period phase. A nonzero component of the drift determines the only possible copy index for a phase, even for a distant edit. For example, Lean checks the first divergence for colour 2 at (−1000001, −1000002) at move **18,000,070** from the same short reference window. `preserved_iff` and `firstDifference_iff` prove both directions of the classification. The question of later re-entry after a first divergence is open for this checker. [Algorithm and correctness](TurmiteLean/Highways/FiniteSeedEdits.lean)

Golly 5.0 and the frozen production TurmiteCore walker agreed on all nine complete field-and-head endpoints checked for the blank, colour-1 and colour-2 starts at moves 69, 70 and 109. At move 69 all three heads are at (−1, −2) facing west. At move 70 the first two are at (−1, −3) facing south, and the third is at (−1, −1) facing north.

## What decreases on an LLRR plateau?

A plateau here is an interval between north-facing returns with the same set of previously departed cells. Choose any list of distinct footprint corners. A corner is a visited cell with two adjacent missing neighbours. Its symbol at a return is 1 or 2. Count one unit for each selected corner carrying symbol 1. Lean proves that the closing count plus all departures at the selected corners during the interval equals the opening count. Each such departure consumes one unit, and a change to the visited set can change which corners enter the count.

The accompanying replay checks all 897 laps of the retained 26,908-move prefix, including a SHA-256 comparison of every physical pose. Of 860 laps with unchanged footprint, 24 departed from a corner and 836 avoided all corners. On tour 39 (moves 500–592), the four corners consumed all four opening units. A bound on total plateau duration still requires control of the laps that avoid every corner.

```sh
python3 scripts/measure_plateau_corners.py
```

[Physical replay](scripts/measure_plateau_corners.py) · [Corner budget and contact bound](TurmiteLean/Parity/PlateauCornerBudget.lean)
