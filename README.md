# TurmiteLean

TurmiteLean is a Lean 4 library about generalised Langton’s ants on the infinite square lattice. With the rule `LLRR`, an ant on a blank grid returns to the origin facing north infinitely often. With `LLRLLR`, its path eventually repeats every 18 steps, shifted one cell west and one cell south. The repository proves both results and develops the geometry of the tiled curves that describe the `LLRR` ant’s laps. [Return theorem](TurmiteLean/Parity/History.lean) · [Period-18 proof](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/docs/llrllr_prefix_highway.md) · [Reconstruction theorem](TurmiteLean/ReconstructionBijection.lean)

A **turmite** here is a single walker with a cyclic word of left and right turns. Each cell stores an index into that word. On each step the walker turns as directed by the current cell, advances that cell's index by one modulo the word length, and moves one square. A **blank start** means all indices are zero and the walker starts at the origin facing north. Under `LLRR`, the first two visits to any given cell turn the walker left and the next two turn it right.

## Which results are where?

The default branch contains the tiling library and the `LLRR` return proofs through the seventh-return study. Later return results and the highway certificates live on separate research branches. Links to results on other branches point to the commit containing the proof.

Three examples can be built from one pinned checkout. They cover a translating `LLRLLR` highway, an expanding `LRLLLRRLRLL` square and the recurrent `LLRR` walk. The same checkout decides whether a finite change of starting colours preserves a certified highway’s entire head path and, if it diverges, gives the first different move. It also proves an exact bound on departures from footprint corners between `LLRR` returns. [Build the three examples and run the seed-edit checker](https://github.com/lcww1/turmite-lean/blob/3f87fc8d87abc4e61f92ad000ad06677f0f7da45/README.md)

### Returns to the origin

At a north-facing return of the `LLRR` ant, hold the cell colours fixed and trace the Truchet curve through the origin. One trip around that curve gives the path of the ant up to its next north-facing return. The proof accounts for every north-facing return, the colours of the cells, the visited set and the edge-crossing counts. It covers a blank grid and, more generally, grids initially zero except for finitely many cells of colour 2. [Return-induction report](docs/return_induction_report.md)

Can two returns look identical in the recorded data? At the seventh blank `LLRR` return, every odd-coloured cell lies on the origin curve. A later proof rules out a proposed alternative colour field at any odd return with the visited set of return 13. It remains open whether two distinct odd returns can share the same visited set, the same turn at every cell and the same stored record of the curves and their surroundings. [Seventh-return report](docs/m6_stage7_residual_components_report.md) · [Return 13 exclusion](https://github.com/lcww1/turmite-lean/blob/d16bdf037d935e47792cd69f7ad4be4d0413c998/docs/m6_stage13_reachability_exclusion_report.md) · [Odd-return hypotheses and status](https://github.com/lcww1/turmite-lean/blob/b6363a65edbba1b33ecfabc65a33be55ebb675a9/docs/m2_plateau_mask_arcs_slide_failure_report.md)

### Highways and recurrent rules

For the seven-letter rule `LLRLRRL`, finitely many painted cells suffice to realise at least **4ⁿ distinct cyclic orders** at each least period 168 + 64n and 216 + 64n, for every n ≥ 0. The same result holds for `LLRLRRLL`. The [short-sweep proofs](https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep) also cover two expanding squares from blank and the conditions that imply the 1,580-move highway of `LRRLRLLR`. Its long approach from blank was simulated.

For words with a single R in the penultimate position, the [two proof lists](https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep/classification) overlap at six lengths. Across both branches 34 cases below 65 remain open. [The onset theorem](https://github.com/lcww1/turmite-lean/blob/b52e73a11718d31acadf0cab404f02cb7e20aae1/TurmiteLean/Highways/SingleRight/Onset.lean) explains how the colours can lag the translating path.

One rule can have infinitely many least highway periods. For every k ≥ 0 a finite colouring makes `LLRLRRLR` repeat after 272 + 64k moves, shifted two cells west and two north. The same word has period 1,000 from blank. [Lean construction and minimality](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/highway) · [Build a highway](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/eight-trillion/#family)

A *highway* is a path that eventually repeats a fixed block of moves, shifted by a nonzero displacement each period. For 86 specified prefixes, appending **any finite suffix** preserves the position, heading and colour read at every step from a blank start. Lean proves the repeating path, its displacement and its least period. For `LLRLLR`, positions repeat up to translation from step 38. Position, heading and the colour read repeat together from step 55. [Certificate method and atlas entries](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/docs/prefix_highway_certificates.md) · [Illustrated companion atlas](https://lcww1.github.io/turmite-highway-atlas/)

For a word starting with `LL` and made entirely of equal pairs (`LL` or `RR`), the blank-start walker returns to the origin facing north at arbitrarily late times. The colour field has mirror symmetry at those returns. Recurrence rules out a highway with nonzero drift. [Paired-turn proof and its relation to *Further Travels with My Ant*](https://github.com/lcww1/turmite-lean/blob/748bb014b8eb3cdbd3dcae10b881fa91584897d8/TurmiteLean/Highways/PairedReturns.lean)

### Growth of the visited region

[Four expanding squares share a geometric proof](https://github.com/lcww1/turmite-lean/blob/6254776975736038c92a657c4c858a9938028877/docs/ExpandingStrips.md). Lean verifies that copying strips on opposite sides composes correctly and gives every new exterior cell a unique source. [Source and four plans](https://github.com/lcww1/turmite-lean/blob/6254776975736038c92a657c4c858a9938028877/TurmiteLean/Highways/GrowingStrips/StripGeometry.lean) · [Field Atlas study](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/two-trillion/#square). That stage combined Lean geometry with executable trace checks.

[The follow-up proofs](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion) start from blank for `LRLLLLLLLLRL` and `LRLLLLLLLLLLLLRL`. The latter returns to the origin 10,412,132 times before escaping permanently. Both fill their expanding rectangles at a limiting rate of one new site per four moves. A [second family](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/cubic) reaches height ten after a cubic delay and adds one site per six moves in the limit. [Exact early waiting times](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/theory) · [Illustrated study](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/eight-trillion/#squares)

From a blank start, `LLLLRRRR` traces each `LLRR` lap twice. This gives an exact relation between their visited regions. For either rule, the time needed to visit a given number of cells has a proved exponential upper bound. Whether a polynomial bound holds for blank `LLRR` remains open here. [Growth-clock results](https://github.com/lcww1/turmite-lean/blob/b6363a65edbba1b33ecfabc65a33be55ebb675a9/docs/m2_growth_clock_integration_report.md) · [Bounds and open growth question](https://github.com/lcww1/turmite-lean/blob/b6363a65edbba1b33ecfabc65a33be55ebb675a9/docs/m2_plateau_reduction_report.md)

How long can `LLRR` keep walking before the next discovery? At any clock, the opening footprint gives a finite deadline. The proof bounds visits to each cell using its opening colour and visits to two perpendicular neighbours. In the 26,908-move blank replay, the 836 corner-free laps form 46 stretches. The longest lasted 2,448 moves, and the longest gap counting partial laps was 3,050 old-cell departures. [Duration theorem, measured stretches and limits of the bound](https://github.com/lcww1/turmite-lean/blob/5b10a6c6b959fd55f91c62d575b691071e7d6443/README.md#how-long-can-llrr-walk-before-discovering-a-cell)

A later result pairs visits two local reads apart. If the surviving signed pairs on rows and columns total at most twice the opening area $m$, a closed plateau lasts at most $6m^2$ moves and an arbitrary discovery gap at most $8m^2$. The condition held across the measured 200-million-move plateau sample. Lean also verifies a 64-cell blank plateau that rules out the stronger one-pair-per-cell bound. The linear premise remains open at unbounded times. [Quadratic criterion, finite counterexample and replay](https://github.com/lcww1/turmite-lean/blob/f0da86ef42c8358e9b8482ceecfcda55f983be62/docs/llrr_paired_departures.md)

A further Lean result explains how four successive visits to a cell can produce two opposite failures. This cancellation alone brings all five later plateaus with excess raw failures below twice the opening area. Pairing consecutive failures on each coordinate line also covers the earlier 64-cell example. On the surrounding discovery gap, choosing the better of two starting alignments per line lowers the count from 131 to 121 against a budget of 128. [Four-visit lemma, five plateaus and the discovery-gap witness](https://github.com/lcww1/turmite-lean/blob/a3f79930319eb3a4d993cdd8231e3f0af00a1a5d/docs/llrr_paired_visit_order.md)

On a later plateau of 2,538,664 cells, even the cheaper alignment on every line leaves 6,132,395 pairs, above the proposed 5,077,328. The excess persists for 194,004 consecutive corner-free laps. Full signed cancellation on the plateau leaves 527,345 pairs, so the original signed bound remains open. [Counterexample, Lean line formula and per-lap bound](https://github.com/lcww1/turmite-lean/blob/b43d004654a8a4e31c54971e5df3448f35a7946c/docs/llrr_flexible_alignment.md)

Across the 194,005 laps of that plateau, matching reflected paths explains much of the cancellation on column zero. The signed remainder is 38 westward pairs. Lean relates the total on all lines to crossings of adjacent lattice cuts and proves a bound for every subinterval of a discovery gap. A blank replay verifies $P\le 2m$ for every discovery-free interval through move 24,857,712,405. Proving the bound for arbitrarily late gaps remains open. [Cut identities, subinterval theorem and gap census](https://github.com/lcww1/turmite-lean/blob/e2b61e85d70aa595c5c1289c3f5d31cf576f3a04/docs/llrr_signed_cut_surplus.md)

A cell visited twice during one lap contributes no lasting signed drift. Lean bounds the extra range between returns by twice the number of sites touched in a discovery gap. This proves the range budget for gaps spanning at most two lap pieces and reduces the many-lap question to the drift at returns. Of 3,826,309 completed gaps in a 50-billion-move blank replay, only the 64-cell gap exceeded the range budget. An eventual bound at all scales remains open. [Lap geometry, prefix ranges and proof status](https://github.com/lcww1/turmite-lean/blob/35a019f8f244582cff318ea9f26f2365502dce9f/docs/llrr_lap_prefix_ranges.md)

For two consecutive visits to a cell starting in LLRR phase 0 or 2, the lap indices decide the exits. Equal parity gives opposite exits. Different parity gives identical exits. Lean bounds the remaining bias using the signed range of those repeated exits, counted in pairs. The new sufficient condition held for all 2,838 measured long gaps above 94 cells. An eventual bound remains open. [Lap parity, signed pair counts and Lean proofs](https://github.com/lcww1/turmite-lean/blob/d25a08ab676bcda9976ce7afa0f0430db5e5c02d/docs/llrr_single_pass_bias.md)

When two neighbouring sites receive reinforcing pairs from the same cell, their scores cancel exactly when their opening rotors agree. Lean proves this rule and shows how the timing of the two scores affects the range. Across the 2,838 measured long gaps above area 94, the smallest limit that worked for consecutive groups with adjustable boundaries was 15 eligible slots. Proving that any fixed limit suffices eventually remains open. [Spatial cancellation, the 15-slot test and its limits](https://github.com/lcww1/turmite-lean/blob/bad948a70f2a4dc99e4d059236d607dadc403c66/docs/llrr_spatial_cancellation.md)

On the row below the origin, only the site directly below it can contribute positive pairs. Lean recovers the row’s signed range to within one unit from return and visit counts. Keeping one central group per line allowed groups of at most two eligible slots outside radius 256 in all 2,838 recorded long gaps above area 94. An eventual bound on the other lines remains open. [Return geometry, the central rectangle and the exterior](https://github.com/lcww1/turmite-lean/blob/d5cfbb3b978cf2c8b2c210cd094be4f97cdf532f/docs/llrr_origin_geometry.md)

For the row below the origin, Lean gives an exact count of negative pairs from reflected visits on odd laps. It bounds the other lines together by counting overflows of the signed score on each line. The combined test passed all 2,835 recorded long gaps above area 400. Eight short gaps exceeded the gate budget, and the eventual area bound remains open. [Odd laps, reflected visits and the remaining lines](https://github.com/lcww1/turmite-lean/blob/30f6df454a2486792c827ac919639b26f2efd7bf/docs/llrr_reflected_traffic.md)

A single column accumulated 4,934 westward overflows without a first touch anywhere in that stretch of the gap. Lean explains how central visits can sustain inward overflow, gives a quantitative condition forcing new touches, and proves the untouched-area bound when the gap lasts at most as many steps as the footprint has cells. In a 60-billion-move replay the bound held above area 59,300. Its eventual validity remains open. [Directional overflow, exploration and the 60-billion-move test](https://github.com/lcww1/turmite-lean/blob/b6c28d4bbdf1820826caf2e25dd979a3f2915bbf/docs/llrr_overflow_growth.md)

An outward overflow starts a separate excursion on its cut. Both cells across the cut can already have thousands of visits. Lean proves that a uniform bound on squared outward overflow per touched site would give the eventual area estimate for outward overflow. The square bound passed every completed gap in the 60-billion-step replay and remains a conjecture. [Outward excursions, site reuse and the square bound](https://github.com/lcww1/turmite-lean/blob/f732719e57eb2c171d91776987a582b83ccdd2c5/docs/llrr_outward_excursions.md)

Only sites with a pending outward half-pair can raise a line’s score during a lap. Lean bounds the total peak excess by cancelling adjacent inward and outward completions in order. One cancellation round removed all three large failures of the coarser estimate in the 60-billion-step replay. The uniform square bound remains open. [Outward prefix peaks and cancellation within a lap](https://github.com/lcww1/turmite-lean/blob/44bee428c17cd95ebeeaa55a7790a77165b4a846/docs/llrr_outward_peaks.md)

In the blank LLRR replay, some outward gains cancelled inward drift from more than 190,000 returns earlier. Lean gives the exact amount of inward drift a line must retain to reproduce its peak. One unit per distinct site on that line sufficed throughout the census. The general square bound remains open. [Cumulative bias between returns and the reserve needed for cancellation](https://github.com/lcww1/turmite-lean/blob/dbcb5eb947b828e0a0fdc55944c3dc56286f10bb/docs/llrr_return_bias.md)

In one gap, 847 lap pieces set 2,091 line records. Lean proves that a site cannot supply outward matches in consecutive pieces and gives the exact contribution of each record. Reflected rows have equal raw outward drift over each complete lap. Separate bounds for gains starting at the threshold and gains from below passed every recorded return gap. The uniform bounds remain open. [Record-setting laps and outward first exits](https://github.com/lcww1/turmite-lean/blob/04f3e9369426117ddda99e41c2e9535e096eaa67/docs/llrr_record_laps.md)

On a line at its threshold, the next positive change counts in full, even after a long pause. In the 847-piece example, delayed continuations supplied 1,664 of the 3,378 units gained at zero deficit. Lean bounds reuse across pauses and gives the least counter capacity that preserves the exact gain. The uniform square bound remains open. [Zero-deficit records and recovery between returns](https://github.com/lcww1/turmite-lean/blob/5eb5541f01b5565b1ffbee62673cfb2e59d1b46b/docs/llrr_zero_deficit.md)

A pending pair can survive thousands of returns. Lean proves that its opening lap’s parity and the sites touched on its first return determine whether it reinforces. When successive contacts with a line have the same parity, a record of gain $g$ against $q$ inward matches requires at least $g+2q$ sites absent from the previous contact. [Survival of pending outward pairs](https://github.com/lcww1/turmite-lean/blob/c26d7ff7864ded26202c89f7a19dcdc520329f18/docs/llrr_pending_survival.md)

One site can contribute to older outward gains several times without any new site being touched in between. Lean proves a three-contact bound per opportunity and checks how many distinct suppliers can contribute in four detailed gaps. The eventual square bound remains open. [Older openings and repeated returns](https://github.com/lcww1/turmite-lean/blob/d3ee5e77b7b62a0e972cf82b7b5aed0b7f1a6d5c/docs/llrr_older_openings.md)

A pair can span several laps without meeting a lightly visited site. Lean shows how departures at a heavily visited site force traffic through neighbouring cells, and bounds the cost of trips that reach the light boundary around the origin. One measured gap needs more area than those trips and that boundary provide together. [How heavy suppliers reach light sites](https://github.com/lcww1/turmite-lean/blob/a3e2a41db6c09d179e92f6fc628b3eb580821d42/docs/llrr_heavy_access.md)

At one gap the square test needs 83 sites beyond the first ring. The checkerboard permits at most 75 in either direction alone. Lean checks an assignment of 89 distinct sites to 89 completed trips using both ends. The eventual bound remains open. [Immediate returns and the two ends of a trip](https://github.com/lcww1/turmite-lean/blob/23949e62679c38ddfd8125df6734f2d72def29d6/docs/llrr_ring_turns.md)

On a boundary edge, both rotors can change on every retry without ever reaching the other side. Lean explains the obstruction at the reflection axis and proves when three crossings force two different destinations. In the gap needing 83 sites, the new proof assigns 83 distinct trips and reflection supplies three further sites. The eventual bound remains open. [Rotor synchronisation at adjacent boundary sites](https://github.com/lcww1/turmite-lean/blob/c9d934f21f3081c3974e751936dd04df580f473c/docs/llrr_rotor_sync.md)

In blank LLRR, two reads at one site on the same lap force visits to all four neighbours. Lean proves that 70 origin departures guarantee four distinct first-ring sites and checks a stronger assignment in all 719 difficult gaps. Each heavy unit gets a different lap through its supplier, with $H$ boundary sites per lap and no site used twice. The eventual square bound remains open. [Heavy suppliers and spatially distinct boundary access](https://github.com/lcww1/turmite-lean/blob/63e7d00048c5f251824d1ffac95c65def9becea0/docs/llrr_supplier_laps.md)

## How the tiling proof works

A **Truchet tile** pairs the four sides of a square with two arcs. Following the arcs from square to square traces curves. Switch the pairing in a finite set of cells and a curve can split in two, or two curves can join. The proof cuts the old curves at the selected cells, keeps the connecting segments and pairs their ends according to the new tiles. This finite graph is the *re-gluing skeleton*. Its connected components correspond one-to-one with the curves in the new tiling that meet the switched cells.

The reconstruction assumes that every path leaving a selected cell along an old curve eventually reaches a selected cell again. This holds whenever every old curve through the selected cells is finite. The library includes an infinite tiling where this condition fails. Curves disjoint from the selected cells are preserved for every tiling. [Geometric hypotheses and examples](docs/milestone_B1_report.md) · [Reconstruction and unaffected curves](docs/milestone_B2_report.md)

The same construction recovers the exact bounding box of the cells supporting each affected curve’s arcs. For sequential switches, count all curves that meet the full selected set at each stage. Then `finalCount + joinCount = initialCount + splitCount`. One example gives intermediate curve counts of 2 → 3 → 2 in one order and 2 → 1 → 2 in another. Both have one split and one join. Lean proves that the individual totals are independent of order. [Box reconstruction](docs/milestone_C1_report.md) · [Join–split identity and examples](docs/milestone_C2_report.md)

Phases II and III describe the affected curves by permutations of the intervals between cuts, then show when a shorter description preserves the exact bounding box. The three catalogues give the hypotheses and Lean names for each phase. [Phase I catalogue](docs/formal_theorem_catalogue.md) · [Phase II catalogue](docs/phase2_formal_theorem_catalogue.md) · [Phase III catalogue](docs/phase3_formal_theorem_catalogue.md)

## Checking the proofs

The project pins Lean 4.34.1 and uses its standard library. With Lean's toolchain manager (`elan`) installed, run these commands from a clone of the default branch.

```sh
lake build                             # Original Truchet reconstruction library
lake build TurmiteLean.Parity.History  # LLRR returns and crossing history
```

The Lean files give each theorem's hypotheses and conclusion. The milestone reports also include manuscript comparisons, examples and open questions. For the original geometry results, the repository preserves the printed statements, the kernel's axiom-dependency audit and the verification log. [Theorem statements](docs/theorem_statements.txt) · [Kernel audit](docs/kernel_axiom_audit.txt) · [Verification log](docs/closure_verification_log.md)

<details>
<summary>Original geometry specifications and milestone records</summary>

* [Closure report](docs/initial_programme_closure_report.md)
* [Manuscript correspondence](docs/manuscript_lean_correspondence.md)
* [Reconciliation issues and unapplied proposals](docs/reconciliation_issues.md)
* [Mathematical specification](docs/mathematical_specification.md)
* [Milestone A report](docs/milestone_A_report.md)
* [B1 geometric specification](docs/milestone_B1_specification.md)
* [B1 verification report and dependency diagram](docs/milestone_B1_report.md)
* [B2 reconstruction specification](docs/milestone_B2_specification.md)
* [B2 verification report and dependency diagram](docs/milestone_B2_report.md)
* [C1 preliminary geometry review](docs/milestone_C1_geometry_review.md)
* [C1 specification](docs/milestone_C1_specification.md)
* [C1 verification report and reconstruction diagram](docs/milestone_C1_report.md)
* [C2 preliminary specification](docs/milestone_C2_specification.md)
* [C2 join–split report and dependency diagram](docs/milestone_C2_report.md)

</details>
