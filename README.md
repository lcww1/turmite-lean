# Three turmite dynamics proofs in Lean

This branch gives reproducible examples of a translating highway, an expanding square and a recurrent walk. It also contains a checker for changes to a highway’s initial colours and bounds on how long the LLRR walker can stay within previously visited cells. The proofs use Lean 4.34.1 and its standard library. [Project overview](https://github.com/lcww1/turmite-lean#readme)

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

The accompanying replay checks all 897 laps of the retained 26,908-move prefix, including a SHA-256 comparison of every physical pose. Of 860 laps with unchanged footprint, 24 departed from a corner and 836 avoided all corners. On tour 39 (moves 500–592), the four corners consumed all four opening units.

```sh
python3 scripts/measure_plateau_corners.py
```

[Physical replay](scripts/measure_plateau_corners.py) · [Corner budget and contact bound](TurmiteLean/Parity/PlateauCornerBudget.lean)

## How long can LLRR walk before discovering a cell?

The 836 corner-free laps form **46 maximal stretches**, totalling 15,328 moves. The longest ran from move 23,160 to 25,608. It consisted of 106 laps, of which 62 lasted just four moves. It used 358 of the 730 previously departed cells and avoided all 30 footprint corners. One earlier lap touched a corner on the same footprint. The next discovery occurred at clock 25,644, partway through the following lap. [Replay and bound calculation](scripts/measure_interior_duration.py)

| Longest interval of each kind in the 26,908-move prefix | Opening clock | End clock (exclusive) | Old-cell departures | Upper bound computed from opening data |
| --- | ---: | ---: | ---: | ---: |
| Complete laps avoiding footprint corners | 23,160 | 25,608 | 2,448 | 14,102,953,304,500 |
| Complete laps on a fixed footprint | 22,716 | 25,608 | 2,892 | 37,636,636,443,024 |
| Any uninterrupted stretch between discoveries | 22,594 | 25,644 | 3,050 | 163,168,929,246,512 |

A discovery is the first **departure** from a cell. The two discovery departures bracketing the last row occur at clocks 22,593 and 25,644. The replay checks every pose against the retained SHA-256 and checks the local inequalities on every maximal stretch of complete laps in the first two categories. The numerical examples come from Python. Lean proves the general bounds for the physical walker. [Replay](scripts/measure_interior_duration.py) · [Lean proofs](TurmiteLean/Parity/InteriorDuration.lean)

### What limits interior visits?

Pick any cell and mark one vertical neighbour and one horizontal neighbour. Checkerboard parity fixes which axis the head arrives on. A passage that avoids both marked neighbours requires one particular turn. In the cyclic sequence L, L, R, R, the opening colour gives at most two units of credit for these passages. Each turn of the other kind uses a marked neighbour and restores one unit. For an interval that returns to its opening position and heading, Lean's `closed_local` gives

```text
visits(cell) + closing credit
    ≤ opening credit + 2 × (visits(vertical neighbour) + visits(horizontal neighbour)).
```

Here visits count departures. For a left turn that avoids the marked pair, the credits at colours 0, 1, 2, 3 are respectively 2, 1, 0, 1. For a right turn the credits are 0, 1, 2, 1. A turn of the other kind contributes twice to the budget because it pays for its own departure and restores one unit of credit. Its passage uses a marked neighbour on the preceding or following step. The equal endpoints make those shifted counts agree. For an arbitrary interval, two unmatched endpoint incidences cost at most four additional units in the local bound. [Local inequalities](TurmiteLean/Parity/InteriorDuration.lean)

Outside the allowed region the visit count is zero. Once two perpendicular neighbours have bounds, the inequality bounds visits to their common neighbour. Summing the resulting cell bounds gives a duration in physical moves. In the first row the allowed region excludes all opening corners. The other two rows use the whole opening footprint. The calculation needs only that region and its opening colours. [Certificate rules and duration theorems](TurmiteLean/Parity/InteriorDuration.lean)

### A deadline from geometry alone

`next_discovery` gives a deadline from the opening footprint at **every** clock and for **any** initial colour field, with the head initially at the origin facing north. The proof works inwards from the four outermost diagonals of the region. For an opening footprint of $m$ distinct cells in a rectangle of $W$ columns and $H$ rows, put $d=1+\lfloor(W-1)/2\rfloor+\lfloor(H-1)/2\rfloor$. Then at most $2m(4^d-1)$ successive departures can stay inside. This follows from `box_duration`, whose per-cell cap starts at zero and obeys $B_{j+1}=6+4B_j$. For a filled square the exponent grows with its side length. The earlier finite-state bound has the area in the exponent. [Geometric duration and next discovery](TurmiteLean/Parity/InteriorDuration.lean) · [Earlier plateau bound](https://github.com/lcww1/turmite-lean/blob/b6363a65edbba1b33ecfabc65a33be55ebb675a9/docs/m2_plateau_reduction_report.md)

Even the colour-sensitive bound in the first row is over five billion times the observed duration. It allows neighbouring cells to use their full budgets independently. A follow-up pairs visits two local reads apart and cancels opposing exits on each row and column. A linear bound on the remaining signed pairs would give quadratic discovery gaps. The proposed coefficient passed 2,047 later plateaus after it was chosen on the first 20 million moves. The all-scale premise remains open. [Quadratic criterion, kernel-checked counterexample and 200-million-move replay](docs/llrr_paired_departures.md)

On the five later plateaus that need cancellation, alternating exits within four visits to one cell already suffice. Pairing consecutive failures on each coordinate line also covers the earlier 64-cell plateau, where cancellation within cells alone exceeds the target. Lean proves both estimates and identifies the remaining charge from same-direction neighbors and odd lines. On the surrounding physical discovery gap, fixed neighbor pairing exceeds twice the area, while choosing either alignment separately on each line brings the count below it. [Visit order on the five plateaus and the discovery-gap counterexample](docs/llrr_paired_visit_order.md)

A longer blank plateau breaks the proposed flexible alignment bound. Across 194,005 laps on 2,538,664 cells it leaves 6,132,395 pairs against a budget of 5,077,328. Full signed cancellation leaves 527,345. Lean gives the exact line formula, bounds same-direction completions within a single lap, and checks the arithmetic on the exported line table. [Counterexample, replay and formal statements](docs/llrr_flexible_alignment.md)

Counting crossings of adjacent lattice cuts explains why column zero retains 38 westward pairs on that plateau. Lean proves an exact total over all lines and a bound on every subinterval from the ranges of their raw departure counts. A blank replay verifies $P\le 2m$ on every discovery-free subinterval through move 24,857,712,405. The all-scale bound remains open. [Signed surplus, proof and gap census](docs/llrr_signed_cut_surplus.md)

A lap can contribute lasting directional drift only from cells it visits once. Lean bounds the additional range between returns by twice the number of touched sites, and proves the range budget outright for any gap spanning at most two lap pieces. In a 50-billion-move blank replay, the 64-cell gap was the only completed gap that exceeded the range budget. An all-scale bound on drift across returns is still open. [Lap geometry, finite thresholds and Lean proofs](docs/llrr_lap_prefix_ranges.md)

For two consecutive visits to a cell starting in LLRR phase 0 or 2, the lap indices decide the exits. Equal parity gives opposite exits. Different parity gives identical exits. Lean bounds the remaining bias using the signed range of those repeated exits, counted in pairs. The new sufficient condition held for all 2,838 measured long gaps above 94 cells. An eventual bound remains open. [Single passes, lap parity and the area bound](docs/llrr_single_pass_bias.md)

When a common predecessor feeds reinforcing pairs at two distinct sites, their scores cancel exactly when the two opening rotors agree. Lean proves this local rule and bounds the full line range using partitions into smaller groups. In the 50-billion-move census, 15 eligible slots was the smallest group limit that worked for all 2,838 measured long gaps above area 94 when the cuts could move. The eventual bound remains open. [Spatial cancellation and adaptive groups](docs/llrr_spatial_cancellation.md)

On the row below the origin, only the site directly below it can contribute positive pairs. Lean recovers the row’s signed range to within one unit from return and visit counts. Keeping one central group per line allowed groups of at most two eligible slots outside radius 256 in all 2,838 recorded long gaps above area 94. An eventual bound on the other lines remains open. [Return geometry, the central rectangle and the exterior](docs/llrr_origin_geometry.md)

For the row below the origin, Lean gives an exact count of negative pairs from reflected visits on odd laps. It bounds the other lines together by counting overflows of the signed score on each line. The combined test passed all 2,835 recorded long gaps above area 400. Eight short gaps exceeded the gate budget, and the eventual area bound remains open. [Odd laps, reflected visits and the remaining lines](docs/llrr_reflected_traffic.md)

A single column accumulated 4,934 westward overflows without a first touch anywhere in that stretch of the gap. Lean explains how central visits can sustain inward overflow, gives a quantitative condition forcing new touches, and proves the untouched-area bound when the gap lasts at most as many steps as the footprint has cells. In a 60-billion-move replay the bound held above area 59,300. Its eventual validity remains open. [Directional overflow, exploration and the 60-billion-move test](docs/llrr_overflow_growth.md)

An outward overflow starts a separate excursion on its cut. Both cells across the cut can already have thousands of visits. Lean proves that a uniform bound on squared outward overflow per touched site would give the eventual area estimate for outward overflow. The light-site square bound passed the 60-billion-step replay. The [longer audit](https://github.com/lcww1/turmite-lean/tree/c4ed13bae311e7c92715c306a3c8eda235ba4492/studies/short-sweep/advance/joint) found two counterexamples to the pointwise bound $O^2\le40s_{32}$. Both still satisfy $64O\le s$. The eventual bound remains open. [Outward excursions, site reuse and the square bound](docs/llrr_outward_excursions.md)

Only sites with a pending outward half-pair can raise a line’s score during a lap. Lean bounds the total peak excess by cancelling adjacent inward and outward completions in order. One cancellation round removed all three large failures of the coarser estimate in the 60-billion-step replay. The uniform square bound remains open. [Outward prefix peaks and cancellation within a lap](docs/llrr_outward_peaks.md)

In the blank LLRR replay, some outward gains cancelled inward drift from more than 190,000 returns earlier. Lean gives the exact amount of inward drift a line must retain to reproduce its peak. One unit per distinct site on that line sufficed throughout the census. The general square bound remains open. [Cumulative bias between returns and the reserve needed for cancellation](docs/llrr_return_bias.md)

In one gap, 847 lap pieces set 2,091 line records. Lean proves that a site cannot supply outward matches in consecutive pieces and gives the exact contribution of each record. Separate bounds for gains starting at the threshold and gains from below passed every recorded return gap. The uniform bounds remain open. [Record-setting laps and outward first exits](docs/llrr_record_laps.md)

On a line at its threshold, the next positive change counts in full, even after a long pause. In the 847-piece example, delayed continuations supplied 1,664 of the 3,378 units gained at zero deficit. Lean bounds reuse across pauses and gives the least counter capacity that preserves the exact gain. The uniform square bound remains open. [Zero-deficit records and recovery between returns](docs/llrr_zero_deficit.md)

A pending pair can survive thousands of returns. Lean proves that its opening lap’s parity and the sites touched on its first return determine whether it reinforces. When successive contacts with a line have the same parity, a record of gain $g$ against $q$ inward matches requires at least $g+2q$ sites absent from the previous contact. [Survival of pending outward pairs](docs/llrr_pending_survival.md)

One site can contribute to older outward gains several times without any new site being touched in between. Lean proves a three-contact bound per opportunity and checks how many distinct suppliers can contribute in four detailed gaps. The eventual square bound remains open. [Older openings and repeated returns](docs/llrr_older_openings.md)

A pair can span several laps without meeting a lightly visited site. Lean shows how departures at a heavily visited site force traffic through neighbouring cells, and bounds the cost of trips that reach the light boundary around the origin. One measured gap needs more area than those trips and that boundary provide together. [How heavy suppliers reach light sites](docs/llrr_heavy_access.md)

At one gap the square test needs 83 sites beyond the first ring. The checkerboard permits at most 75 in either direction alone. Lean checks an assignment of 89 distinct sites to 89 completed trips using both ends. The eventual bound remains open. [Immediate returns and the two ends of a trip](docs/llrr_ring_turns.md)

On a boundary edge, both rotors can change on every retry without ever reaching the other side. Lean explains the obstruction at the reflection axis and proves when three crossings force two different destinations. In the gap needing 83 sites, the new proof assigns 83 distinct trips and reflection supplies three further sites. The eventual bound remains open. [Rotor synchronisation at adjacent boundary sites](docs/llrr_rotor_sync.md)

In blank LLRR, two reads at one site on the same lap force visits to all four neighbours. Lean proves that 70 origin departures guarantee four distinct first-ring sites and checks a stronger assignment in all 719 difficult gaps through 120 billion steps. Each heavy unit gets a different lap through its supplier, with $H$ boundary sites per lap and no site used twice. The eventual square bound remains open. [Heavy suppliers and spatially distinct boundary access](docs/llrr_supplier_laps.md)

The single-visit sites of an LLRR lap determine every double visit. Lean proves the pairing rule and a sharp lower bound on simultaneous supplier and boundary visits. Through 180 billion steps the three-credit inequality passed 841 of the 843 gaps where $U<H^2$. In the other two, even the entire light population was smaller than $H^2$. A later threshold remains open. [Why double visits coincide and where three credits fail](docs/llrr_three_credit.md)

A repeated outward edge forces a trip through the gate and back. For a landing at radius $R$, Lean proves $2s\ge 3R+2$ and reduces the eventual $64O\le s$ target to bounding shortages in dense radial bands. Through 250 billion steps, all 232,431 occupied bands above opening area 55,776 supplied at least 77 distinct sites per charge using just the two endpoint phase fields and head positions. The eventual bound remains open. [Radial expansion, endpoint reconstruction and the 64-site bound](docs/llrr_radial_expansion.md)

Near the gate, an outward charge at the same or a lower line score requires a recovery of at least $2b+1$ from an intervening low, where $b$ is the line tolerance. Lean bounds central charges by raw score rises and falls. Through 300 billion steps, 89.6% of repeated source uses set new line records. The proof gives a conditional route to $64O\le s$ allowing central demand to grow with the footprint. [Central reuse, line growth and the remaining estimates](docs/llrr_central_reuse.md)

Neighbouring cuts can reach large outward biases at different clocks without adding a site. Lean gives the exact shared-cut correction and a test for the first possible failure of $U^2\le30s$, where $U$ sums the initial central heights. Across 11,909,107 complete gaps through 350 billion steps, the tightest prefix reached 2,755 at 253,131 touched sites. One more unit would have exceeded the bound. Its eventual validity remains open. [Aggregate heights, changing clocks and the 424-step window](docs/llrr_aggregate_heights.md)

From a checkout of the `lean/corner-free-duration` branch, run

```sh
lake build TurmiteLean.Parity.InteriorDuration
python3 scripts/measure_interior_duration.py
```
