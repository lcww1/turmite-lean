# TurmiteLean

TurmiteLean is a Lean 4 library about generalised Langton’s ants on the infinite square lattice. With the rule `LLRR`, an ant on a blank grid returns to the origin facing north infinitely often. With `LLRLLR`, its path eventually repeats every 18 steps, shifted one cell west and one cell south. The repository proves both results and develops the geometry of the tiled curves that describe the `LLRR` ant’s laps. [Return theorem](TurmiteLean/Parity/History.lean) · [Period-18 proof](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/docs/llrllr_prefix_highway.md) · [Reconstruction theorem](TurmiteLean/ReconstructionBijection.lean)

A **turmite** here is a single walker with a cyclic word of left and right turns. Each cell stores an index into that word. On each step the walker turns as directed by the current cell, advances that cell's index by one modulo the word length, and moves one square. A **blank start** means all indices are zero and the walker starts at the origin facing north. Under `LLRR`, the first two visits to any given cell turn the walker left and the next two turn it right.

## Check the results

[How often does a biased mirror ant come home?](studies/biased-homecomings/PAPER.md) For every fixed unequal bias, homecomings per move converge with probability one in the ideal redraw. At two-thirds right, the limiting average lies between **101,946 and 101,971 homecomings per million moves**. [Lean results and remaining hypotheses](studies/biased-homecomings/Verification.md) · [Finite calculations](studies/biased-homecomings/calculation/)

[How often does the mirror ant come home?](studies/homecomings/PAPER.md) At balance at least half the completed trips take just four moves in the long run, yet the fraction of time spent on them tends to zero. The [technical supplement](studies/homecomings/Supplement.md) extends the return bound to every reachable starting history. [Lean results and remaining hypotheses](studies/homecomings/) · [Uriel’s original argument](studies/homecomings/sources/Uriel.md)

[The phase transition at balance](studies/phase-transition/PAPER.md) shows why the mirror ant’s mean return time grows much faster than its mean exit distance as the odds approach equality. At balance half of first laps take just four moves, yet their mean length is infinite. [Lean proofs and verification](studies/phase-transition/)

[How much time does blank RRRLL spend far from home?](studies/rrrll-occupation/) More than 99% of the first trillion moves start within 49 rooms of home. The Lean proof extends [Josh Miller’s *Homing Ants*](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd) to give a faster decay bound for RRRLL. Its additive error vanishes at every return to the initial room.

[Blank RRRLL through a trillion moves](studies/rrrll-193/) improves the [previous bounds](studies/rrrll-194/) from 194 to **193** for the right-hand room and from 195 to **194** for the head in each coordinate. The proof extends [Josh Miller’s *Homing Ants*](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd) by tracking the order of visits on the last two lines before a new record. Lean also checks [bounds through 10³⁰ moves](studies/rrrll-193/Confirm193.lean).

[Four consecutive LRRRL blocks](studies/lrrrl-four-blocks/) require 856 points but can supply only 845. Lean proves that the relative deficit of **11/1,916** is optimal and checks a separate [two-square obstruction](studies/lrrrl-two-square-conflict/) where every independent linear score fails.

[The optimal sixth-visit weight](studies/lrrrl-optimal-sixth/) extends the three-square obstruction to unbounded local visit counts under skip and missed-edge caps. Doubling only the central sixth visit gives nine against ten. Lean proves the bound and the unique optimal ratio among weights on the nine comparisons.

[Two score obstructions for clockwise LRRRL squares](studies/lrrrl-score-obstructions/) proves the five-square deficit of 1,086 against 1,087 and a three-square deficit of eight against nine. Lean also checks that dropping any one of the nine individual comparisons restores local compatibility.

[The sharp joint cost of fifth and sixth visits](studies/lrrrl-paired-visits/) gives the minimum number of exterior R visits for every pair of marked counts on a clockwise LRRRL square. Lean verifies the bound, explicit histories attaining it and a consequence for neighbouring squares.

[Four local obstructions for clockwise LRRRL squares](studies/lrrrl-sixth-visits/) includes a two-contact proof using only sixth arrivals, its extension to unbounded visit counts, and two score proofs. Lean checks a witness for each way of dropping one comparison from the ten-test obstruction.

[A first- and fifth-visit obstruction for LRRRL](studies/lrrrl-first-fifth/) extends the three-contact proof to arbitrarily many visits under explicit phase, crossing and exterior-turn conditions. Lean checks the obstruction. Ten concrete histories show why the pooled budget of eight is sharp.

[Two three-square obstructions for LRRRL](studies/lrrrl-three-square-proofs/) proves two local incompatibilities in Lean. One uses visits through six. The other needs just two first visits and one fifth visit.

[Four steps rule out mean 114 on the LRRRL equality graph](studies/lrrrl-four-step/) checks all twelve cycles on the supplied 74 rows. Even the closest histories force eleven impossible starts. Lean checks a four-step contradiction for every cycle under translation by (2,2).

[Three clockwise squares cannot share these LRRRL histories](studies/lrrrl-three-squares/) gives a local obstruction involving 16 weighted visit positions. Lean proves that the three squares can supply at most 23 of the 24 units required.

[Shared corners and the cost of a fifth arrival](studies/lrrrl-capacity/) proves a weighted capacity inequality for LRRRL squares. Lean checks sharp bounds for opposite corners and rules out the twenty supplied equality cycles for a proposed (2,2) translation.

[Thirteen reads from every finite planar LRRRL start](studies/lrrrl-thirteen-reads/) extends Josh Miller’s five-read argument by counting the four rooms around each cell. Infinitely many distinct sites reach thirteen reads, with no speed restriction. Lean checks the counting argument under explicit hypotheses. C++ checks the integer certificate. The existence of an LRRRL highway remains open.

[Twelve reads from every finite planar LRRRL start](studies/lrrrl-twelve-reads/) combines Josh Miller’s five-read argument with a bound on overlapping rooms. Infinitely many distinct sites reach twelve reads. Lean checks the projected theorem and its finite score inequalities. The geometric projection and C++ domain enumeration are separate.

[Five-mark scattering](studies/five-mark-scattering/) independently checks Uriel’s 104-out, 104-back law across 68 starts and 22 fresh phases of the ordinary ant. From lap 21 counted at pose onset, 444 cases return 208 moves later per extra lap and 1,052 stay east.

[Any bias keeps the mirror ant near home](studies/mirror-bias/PAPER.md) shows that even a slight preference for one turn makes the range grow logarithmically with the number of trips home. At balance, at least half of all laps in the long run take just four moves. [Percolation supplement](studies/mirror-bias/PERCOLATION.md) · [Lean proofs and replay](studies/mirror-bias/)

[Six skips on a clockwise LRRRL square](studies/lrrrl-six-skips/) gives a sharp local bound. With 16 visits to each fresh corner, the ant can traverse at most 44 edges of that square, counting repetitions. The hand proof and Lean verification allow arbitrary excursions between visits. The highway question remains open.

[How many locks does the mirror ant leave behind?](studies/lock-counts/PAPER.md) shows that homecomings with at most any fixed number of locks become rare. At balance, at least three eighths of laps in the long run take just four moves. [Lean proofs and independent verification](studies/lock-counts/)

[The mirror ant may never start over](studies/never-start-over/PAPER.md) answers the reset question. From a free start with both turns possible, the ant has a positive chance of never resetting. With probability one it comes home infinitely often but resets only finitely many times. [Lean proofs and independent verification](studies/never-start-over/)

[Coming home and starting over](studies/coming-home/PAPER.md) asks when the mirror ant leaves every tile free again. From a free start with both turns possible, the chance of a reset within two laps is at least one half. Yet the expected wait is infinite and resets have zero density almost surely. [Lean proofs and independent verification](studies/coming-home/)

[Paired exits and infinite means in the mirror redraw](studies/paired-exits/PAPER.md) proves that from a free start at balance, all laps finish almost surely and every lap has infinite mean length. Each consecutive pair shares an exit. [Lean proofs and independent verification](studies/paired-exits/)

[Why every mirror lap closes](studies/mirror-half-plane/PAPER.md) gives a direct Lean proof that the mirror redraw almost surely returns home after every lap. With equal turn counts and a free start, every odd-numbered lap has infinite mean length. [Proofs and replay](studies/mirror-half-plane/)

[What the doubled ant remembers](studies/doubled-ant/PAPER.md) reconstructs lap signatures from unordered corner observations of the doubled ant. Counts at multipliers 1, 2, 3 and 5 determine the number of distinct records at every multiplier. [Lean results and experiments](studies/doubled-ant/)

[What the mirror redraw remembers](studies/mirror-redraw/PAPER.md) explains when different rules give the same distribution of paths in the randomised mirror walk from *slow-ants*. In two ten-letter examples, the ants follow identical paths for a million moves per seed while reading different colour indices on nearly 40% of moves. [Proofs and replay](studies/mirror-redraw/)

[Exact local colour counts](studies/corner-counts/PAPER.md) explains why the blank ant `RRRRRRRRLLLL` produces exactly 296 of the 524 records allowed by the mirror model in *slow-ants*. The [Lean proofs](studies/corner-counts/) cover every positive dilation of `RRRRLL` and `RRLL`.

[Exact lap repetition for even runs](studies/even-dilation/THEOREM.md) proves that from blank, repeating each letter of an even-run word k times repeats every lap k times, cell for cell and heading for heading. The [Lean proofs](studies/even-dilation/) also give the board throughout each lap and identify exactly when the initial phase permits a crossing invariant.

[LRLL from one painted cell](studies/prepared-lrll/) transfers Henrique Balieiro’s RLRR Start05 proof. With index 3 at (−1,0) and zero elsewhere, the north-facing ant at the origin makes expanding circuits and has no translating highway. The blank start remains open.

[Discovery rates for three expanding squares](studies/expansion/) proves that `LLLLLRLL`, `LLLLRLLL` and `LRRRLLLR` discover distinct sites at limiting rates 1/12, 1/10 and 1/2 per move from blank. The same stage verifier gives a horizontal growth law for the westward strip and checks the three-phase sweeper transition.

[Velocity and highways](studies/velocity/) proves that every nonempty L/R word has a rational limiting velocity from every valid finite seed and every initial pose. The velocity is nonzero exactly on translating highways. Otherwise even the running maximum displacement is sublinear. This formalises the square-lattice ant case of [Tim McNamara’s record argument](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-record-speed/PROOF.md).

[LRRRRRRLLLLLRRLR](studies/four-edges/) sets a new record on each of the four sides in every circuit after move 99,998,249,179. Each circuit takes 16 additional moves. Every fixed finite set is eventually abandoned and no translating highway is possible. This computer-assisted proof uses a [compiled Lean replay](studies/four-edges/run-verified/computed.txt) of 99,999,040,109 moves from blank. The kernel checks the [implication](studies/four-edges/Conclusions.lean) from its result. Kernel evaluation of the full entrance remains open.

[An infinite family with logarithmic growth](studies/delayed/) covers every full match of `(?:L{3,}RR)+L*` and its reflection `(?:R{3,}LL)+R*`. From any valid finite seed and any pose, maximum coordinate displacement is Θ(log T). Some fixed site recurs, no translating highway is possible, and arbitrarily late first returns can be arbitrarily long and wide together. Literal powers allow paint in every phase of the larger alphabet. The [Lean theorem](studies/delayed/Family.lean) generalises the 167 blank cases using Josh Miller’s finite-start and mixed-word results.

[LLRRL record excursions](studies/record-excursions/) bounds the number of home-face intervals that raise the site record by a logarithmic function of time. An unfinished interval can count. Bounding the total gain on these intervals remains open.

[LLRRL landing squares and origin cuts](studies/llrrl-crossings/) connects the two counts and characterises logarithmic growth using cuts observed at different times. Given the saved trillion-move face counts at radius 36, Lean guarantees good inner-half cuts at the first arrivals at radii 37–50. The all-time upper bound remains open.

[First contact and layer 28](studies/first-contact/) follows LLRRL to 48 trillion and LRRLL to 81,019,708,571,648 moves. A late first-read deficit distinguishes two proposed trip budgets. Lean proves a conditional logarithmic bound from a test at first rises. Its all-time hypothesis remains open. LRRLL layer 28 qualified at move 79,279,151,638,129, 0.0404366% later than the published same-rule forecast.

[Pre-read warnings and layer 27](studies/before-read/) follows LLRRL to 24 trillion moves and LRRLL to 48 trillion. Lean verifies both LLRRL home-trip bounds through 38,724,000 moves and proves a necessary warning before any later failure. A separate sufficient test for logarithmic growth uses one comparison per shell. LRRLL layer 27 qualified at 40,793,387,052,172, 0.097049% earlier than predicted. [Layer 28 forecasts](studies/before-read/forecast28.txt).

[Six exceptional trips and layer 26](studies/shared-height/) extends LLRRL to 12 trillion and LRRLL to 24 trillion moves. Lean proves both LLRRL home-trip bounds through move 12,405,772 at every height. The all-time bounds remain open. LRRLL layer 26 qualified at 20,956,390,820,350, 0.06629% earlier than forecast. [Layer 27 predictions](studies/shared-height/forecast27.txt) were fixed before the next extension.

[Home trips and layer 25](studies/home-trips/) follows LRRLL through twelve trillion moves. Layer 25 qualified at 10,764,037,500,988, 0.22188% later than the same-rule forecast. [Layer 26 forecasts](studies/home-trips/forecast26.txt) were fixed before continuation. For LLRRL both home-trip bounds held through six trillion moves. [Lean proves](studies/home-trips/PROOF.md) the first three groups in each test for all time and shows why a choice of one, two or three heights would suffice. The uniform proof remains open.

[Completed trips and layer 24](studies/completed-trips/) follows LRRLL through six trillion moves. Layer 24 qualified at 5,502,930,142,979, 0.06968% later than the same-rule forecast. For LLRRL, all 45,211 assignments through 1.5 trillion moves passed. The [conditional proof](studies/completed-trips/PROOF.md) explains why a uniform supply of distinct completed trips would imply logarithmic growth. The [layer 25 forecasts](studies/completed-trips/forecast25.txt) are fixed before continuation.

[Return costs and westward records](studies/return-costs/) follows LRRLL through three trillion moves. Layer 23 qualified at 2,815,979,917,351, 0.04322% earlier than the same-rule forecast. [Layer 24 predictions](studies/return-costs/forecast24.txt) are fixed before continuation. For LLRRL, [Lean proves](studies/return-costs/PROOF.md) a colour-based growth criterion and disjoint inward crossings for a class of returns. The all-time growth bound remains open.

[Westward records and exterior credit](studies/west-returns/) tests the layer 22 forecast for LRRLL through 1.5 trillion moves and examines 18 advances. The same-rule forecast was early by 0.0097%. For LLRRL, [Lean proves](studies/west-returns/PROOF.md) the first right turn beyond a cut cannot cause a shortfall. Later turns remain the open case. The [layer 23 predictions](studies/west-returns/forecast23.txt) are fixed before continuation.

[Five phases at equal exposure](studies/five-phases/) compares face visits through 2³⁸ moves per rule. The LRRLL extension to 750 billion tests the [layer 21 prediction](studies/layer-visits/transfer/next.txt). Lean proves how a westward sweep prepares the next column and characterises logarithmic growth by the fraction of passing cuts. A separate computational check finds no exterior deficit below the running LLRRL radius at any move through one trillion. The all-time claim remains open.

[Layer visits and home excursions](studies/layer-visits/) proves that logarithmic growth is equivalent to finding a sufficiently visited face layer at a fixed fraction of each large record radius, for any of the five uniform starts. Whether the four shifted starts satisfy this condition remains open. The study includes a trillion-move LLRRL run, an LRRLL layer-20 forecast and a [record explorer](studies/layer-visits/VIEW.html).

[One face layer across five phases](studies/llrrl-layers/) gives a sufficient visit threshold for logarithmic growth. The LLRRL extension through 2³⁸ moves also found a 5×5 patch at radius 34 that forces a colour payment beyond two hops under the specified radial constraint. Lean verifies the layer bound and the obstruction. The uniform visit hypothesis remains open for the shifted starts.

[Logarithmic growth for 167 blank walks](studies/logarithmic/) gives a separate Lean proof for each [literal spelling](studies/logarithmic/theorems.csv). The maximum coordinate distance through move T grows as Θ(log T). No translating highway is possible. Arbitrarily late first returns ending on a nonzero read can be arbitrarily long and wide together. The study extends [Josh Miller’s blank RRRLL proof](https://github.com/josh150/rrrll-logarithmic-growth/tree/a113641a1e73fc54e25b547cce4722e2f3e37c6a).

[LLRRL on the blank board](studies/llrrl/) reflects to phase one of Josh Miller’s RRRLL. Lean proves the logarithmic lower bound and a sufficient board-colour test for the upper bound. All 272 tests at the first 32 distance records passed through 2³⁶ moves. The upper bound remains open. The study builds on Tim McNamara’s work on shifted starts.

[LLLRR from every finite seed](studies/lllrr/) connects Josh Miller’s RRRLL theorem to our walker by reflection. Lean proves logarithmic growth of the maximum distance, excludes a translating tail and gives arbitrarily late first returns of unbounded duration and radius. All positive literal powers inherit the blank path.

[Induction on return radius](studies/radius-induction/) gives a finite entrance test at each radius. For LRL, Lean proves infinitely many first returns of radius at least four on distinct cells. The [moving square and boundary equations](studies/radius-induction/#the-moving-square-and-the-boundary-equations) justify a smaller test for every radius. The [earlier-write argument](studies/radius-induction/#earlier-writes-at-consecutive-cuts) now connects consecutive last entrances. The [replacement bound](studies/radius-induction/#replacement-between-last-crossings) converts a limit on first contacts into a required rate of new writes. The [upper bounds](studies/radius-induction/#upper-bounds-on-useful-replacements) separate useful writes from returns in the same gap. For writes surviving [five or more entrances](studies/radius-induction/#how-many-writes-can-cross-five-entrances), the limit is six per column. The [one-to-four entrance calculation](studies/radius-induction/#writes-crossing-one-to-four-entrances) gives conditional bounds on faster replacements. The radius-seven cap remains open.

[Return excursions](studies/return-excursions/) prove that arbitrarily wide returns are equivalent to unbounded memory ages for mixed words on finite seeds. [Four blank walks](studies/return-excursions/#four-blank-walks-with-unbounded-ages) have first returns of unbounded age and radius outside every finite set.

[Short powers and the 65,536 bound](studies/short-powers/) transfer exact paths to all literal powers. For nine roots Lean excludes onset plus period at most 65,536 and checks counterexamples to mirror symmetry at north-facing returns.

[Five short exclusions](studies/short-exclusions/) give exact growth clocks for four eight-letter rules proved from blank and for `LRLRRR` conditional on a replayed entrance. The study includes build commands, theorems and axiom reports.

[Exact sweeper memory](studies/sweeper/) builds on T.S. McNamara’s five-stage construction. Lean proves exactly how many past writes remain useful at the extremes of each cycle, how far they reach and the longest gap between writing and reading. The prepared seed is unconditional. The blank-start result uses finite replay checks. [Build separately with Lean 4.35.0](studies/sweeper/REPLAY.md)

From the root of a full clone with Git, elan and Python 3 installed, run the period-18 example in an isolated temporary directory.

```sh
python3 studies/verification/check_prefix.py
```

[Reproduction guide and source revisions](studies/verification/) · [Axiom audit for the 86 prefix entries](studies/verification/prefix-axioms.txt) · [All results and open questions](RESULTS.md)

## Which results are where?

The [open-problem register](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#questions) pairs specific questions with their current evidence and what would settle them. See the [single-right classification](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-02), [blank reachability](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-04) and [growth of LLRR](https://lcww1.github.io/turmite-highway-atlas/open-problems.html#OP-05).

| Question | Result and scope |
|---|---|
| Why does `LLRR` keep returning? | [Return induction](TurmiteLean/Parity/History.lean) starts from the blank walk. The [later studies](RESULTS.md#returns-to-the-origin) use pinned research branches. |
| What if the only `R` is the penultimate turn? | From blank, the [least highway period](docs/single_right_reuse.md) is 56n − 52 for every length n ≥ 690 and 80n − 68 at lengths 65, 143 and 283. For n ≥ 7, [the search for further exceptions](studies/verification/#single-right-classification-review) remains open. |
| How can a proof exclude a highway? | [Rebuild an expanding square from blank](studies/coverage/) or inspect the east-square and widening-strip examples in the same isolated project. |
| How much history does a highway need? | [The memory criterion](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/memory) concerns mixed words on a finite initial colouring. |
| Why can the same word have different memory requirements? | [Square-root lookback and live sites](https://github.com/lcww1/turmite-lean/tree/4b8b8e7e96eda1ac42ea5b54a083e0713ddb1173/studies/short-sweep/mechanisms) give conditional bounds for two finite starts and an exact counting identity. [Compare the six starts](https://lcww1.github.io/turmite-highway-atlas/sweep-mechanisms.html#memory). |
| Which turn orders are reachable? | [The period-812 proof](https://github.com/lcww1/turmite-highway-atlas/blob/v1.48.0/PERIOD812.md) combines sources from both repositories. |
| How does the visited region grow? | [Growth studies](RESULTS.md#growth-of-the-visited-region) separate limiting results from finite measurements and conjectures. |

The [Highway Atlas](https://github.com/lcww1/turmite-highway-atlas) maintains the literal-rule ledger, onsets and replay data. The [Field Atlas](https://github.com/lcww1/turmite-field-atlas) records experiments and observations. This library indexes formal statements and their assumptions.

The default branch contains the tiling library, the `LLRR` return proofs through the seventh-return study and the single-right proofs. These include [period 620 at length 12](TurmiteLean/Highways/SingleRight/Checked12.lean) and a [reduction to 584 remaining lengths](TurmiteLean/Highways/SingleRight/ReuseProgress.lean). [The length-39 proof](studies/single-right-39/) leaves 558 lengths, including 18 below 65.

Later return results and other highway certificates live on separate research branches. Links to results on other branches point to the commit containing the proof.

Three examples can be built from one pinned checkout. They cover a translating `LLRLLR` highway, an expanding `LRLLLRRLRLL` square and the recurrent `LLRR` walk. The same checkout decides whether a finite change of starting colours preserves a certified highway’s entire head path and, if it diverges, gives the first different move. It also proves an exact bound on departures from footprint corners between `LLRR` returns. [Build the three examples and run the seed-edit checker](https://github.com/lcww1/turmite-lean/blob/3f87fc8d87abc4e61f92ad000ad06677f0f7da45/README.md)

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

## Licence and reuse

Liam Welsh’s original code and Lean proofs use the [MIT licence](LICENSE). His original research text, figures and datasets use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). [Scope, attribution and third-party material](REUSE.md)
