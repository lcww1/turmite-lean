# Induction on the radius of an LRL return

**Kernel result.** Start LRL on any finite valid colouring, from any position and heading. After every time cutoff, outside any specified finite set of base cells, there is a first return that reads a nonzero colour after reaching distance at least four from the cell. Distance is the larger absolute coordinate difference. Every exact positive power of LRL has this property from blank.

The theorem `LRL_four` in [Applications.lean](Applications.lean) has no search hypothesis. The checker establishes the case r = 3 of the barrier below. The numeral r means the largest radius a putative counterexample is allowed. A barrier at r forces a return of radius at least r + 1. The [larger external calculations](https://github.com/lcww1/turmite-field-atlas/tree/main/data/short-sweep/induction) have a different verification boundary.

**Open step.** The general induction reduces the all-finite-seeds problem to ruling out a family of special translating trajectories. There is no proof yet that every larger step succeeds. In particular `LRL_target` takes an explicit hypothesis.

## What a counterexample would look like

At clock j the head reads the old colour before writing and moving. A run is `Quiet w s r N` if, whenever a read at j is nonzero, each position since the previous departure from that cell and at or after N is within r of the cell. Positions before N are ignored. If there was no such departure in the interval, check all positions from N. A `Trip` uses two actual consecutive departures from one cell with a nonzero read at the second. It may return with a different heading.

1. [Radius.lean](Radius.lean) proves that some eventual quiet radius exists exactly when some eventual age bound exists. Staying within a square bounds the duration of any segment by the [confinement theorem](../return-excursions/Wide.lean). No mixed rule can repeat a complete state.
2. [Barrier.lean](Barrier.lean) takes an arbitrary sufficiently late **last entry** perpendicular to a positive drift component. Rotate the picture to face east and put the entry at (0,0). The future stays in x ≥ 0. Erase colours on sites the future never uses. Induction shows the head and all future reads agree at every step. At a remaining nonzero site's first future visit, quietness bounds its distance to both the entry and the preceding position (−1,0). All paint needed therefore fits in **0 ≤ x < r, −r ≤ y ≤ r**. No earlier excursion or reachable boundary state has to be guessed.
3. `Barrier w r` says no such starting rectangle allows the ant to remain in front of the cut and remain quiet forever. [Induction.lean](Induction.lean) proves equivalence to the forced-trip statement for **all finite seeds** at that r. A failure at r + 1 after success at r gives a finite seed that translates, stays in front of its cut and has arbitrarily late first returns of radius **exactly r + 1** outside any finite set of base cells. No nonzero read on that run exceeds the same radius. We call this condition `Saturated w (r+1)`.
4. The exact induction step is `Barrier w (r+1) ↔ Barrier w r ∧ ¬Saturated w (r+1)`. Thus excluding saturation at every larger radius is necessary and sufficient for unbounded ages on all finite seeds. It is sufficient for the blank start. A counterexample using a different seed need not be reachable from blank.

## The moving square and the boundary equations

[Moving.lean](Moving.lean) implements the square with coordinate spans r, so there are (r + 1)² cells. On leaving the square the head moves the lower corner by one step. For any site still in the old square, membership after sliding is equivalent to being within r of the new head. Thus `retained_iff` checks the whole stretch from a write through its next read. Under `Quiet` any nonzero first return satisfies `quiet_retains`. Reintroducing a previously evicted site does not restore its old write.

For LRL there is also a restriction on the initial colours at a distant crossing. Index a unit face by its lower left corner. Put one bit on each cell, set when the colour is 1 or 2. The bit toggles on L, and only on L.

* [Parity.lean](Parity.lean) proves `right_charge`. For every face of the incoming right face's checkerboard class, sum the four corner bits and add one if this is the current right face. The sum modulo two is conserved. An R leaves that face unchanged. An L transfers the marker across the very corner whose bit toggles.
* [Cut.lean](Cut.lean) rotates the entry direction to east by quarter turns. At a cut beyond the initial head and paint, every right face wholly ahead of the cut has even corner sum. The current right face straddles the cut.
* [Gate.lean](Gate.lean) constructs a potential on the other class of faces. Each site is an edge joining its two diagonal left faces. Its bit is the sum modulo two of their potentials. `edge_potential` builds this assignment by integrating up and down the boundary and extending one column at a time. It applies to the entire half-plane.
* `cut_iff` in [Cut.lean](Cut.lean) proves `CutBarrier r ↔ Barrier LRL r`. A counterexample would translate and hence admit a sufficiently distant last entrance. Use the full physical tape there to construct the potential **before** trimming. The trimmed tape need only agree on sites actually queried. This includes initial zero reads. Imposing conservation on erased sites could reject a genuine counterexample.

`cut_trips` gives the consequence of a successful constrained test at any r. It has an explicit `CutBarrier r` premise. The [external enumeration](https://github.com/lcww1/turmite-field-atlas/tree/main/data/short-sweep/induction) is separate from the unconditional kernel result above. Both check modes build the moving square and parity proofs and compare the [axiom report](cut-axioms.txt).

## Earlier writes at consecutive cuts

[Supply.lean](Supply.lean) connects the independent entrance tests to one physical history. An old site is counted only if the ant actually queries it, with nonzero colour on that first read after entry. `reuse_iff` identifies this set with the nonzero sites of the trimmed tape. `reuse_pair` bounds its pairwise diameter by the quiet radius.

Let tⱼ be the clock of the last arrival from column j−1 into j. `crossings` proves existence at all sufficiently distant levels in a direction of positive displacement. `FinalCross` indexes the step by its **departure**, so the Lean variable for this crossing is tⱼ−1.

* `resupply` proves that an old site more than r away from an earlier position must be visited again **before** entry. Its first read after that earlier position is zero. Its final write before entry stays in the moving square until the first read after entry.
* `supply_fence` bounds these visits between crossings. In particular, with r = 7, reuse in column j+5 or j+6 after tⱼ forces an earlier zero read there between tⱼ₋₂ and tⱼ. By `two_intervals` either the interval beginning at tⱼ₋₂ reaches offset seven, or the interval beginning at tⱼ₋₁ reaches offset six.
* `window_exact` and `overlap` extract a genuine first return at the upper radius. `eleven` specialises to LRL at cap seven. Its two numerical inputs are the [cap-six depth test](https://github.com/lcww1/turmite-field-atlas/tree/main/data/short-sweep/induction/six/) and [old-site restriction](https://github.com/lcww1/turmite-field-atlas/tree/main/data/short-sweep/induction/seven/). For a quiet tail and a cut beyond the initial paint at the start of that tail, those inputs force a nonzero first return of **exactly seven** on [tⱼ, tⱼ₊₁₁).

Both numerical hypotheses of `eleven` remain explicit. The external searches still need their own verification. These implications do not prove the radius-seven barrier. Both build modes check the [axiom report](supply-axioms.txt).

## Replacement between last crossings

Take the interval from arrival tᵢ through departure tᵢ₊₁−1. Count a site as active at its start if its colour is nonzero and the future actually queries it. Let Sᵢ be this count. Write Cᵢ for the number of active sites visited in the interval and Bᵢ for sites written in the interval that are active at the next arrival.

* [Renew.lean](Renew.lean) identifies Cᵢ with nonzero first contacts and Bᵢ with final writes supplying a nonzero future read. The same site can contribute to both. Untouched sites cancel, so **Sᵢ₊₁ + Cᵢ = Sᵢ + Bᵢ**. The theorem `seven_turnover` proves that every site active at the end of seven intervals has been written during them and every site active at the beginning has been used. Counts in these proofs use a common finite list. A duplicate-free box covering all sites counted in a finite comparison suffices.
* [Prefix.lean](Prefix.lean) treats the uncertainty about which observed entrances are final. At any departure, some number of actual final crossings have occurred. The last crossing to each such level is unique even in the observed prefix. If the first n complete intervals cost at most Kn for all n ≤ L, the true history must pass the `Feasible` test until the next crossing after those L intervals. The current, unfinished interval is charged only for reads already seen. The pair of peak constraints from `crossing_peaks` applies only to completed intervals. For L ≥ 2, reaching the final entrance at offset L requires a previous visit to offset at least L+5. Thus `failed_prefix` converts a failed test through depth L+4 into a block of n ≤ L intervals costing more than Kn.
* [Budget.lean](Budget.lean) converts such a strict excess at every start into a lower bound for actual replacement. For a D-periodic count and equal endpoint stocks, `period_replacement` proves **L Σ Bᵢ ≥ (KL+1) D** over one period. The proof rotates the cost sequence at a maximum of its centred partial sums. Even without periodicity, `reset_bound` and `frequent_replacement` bound the length of a run of small supplies given a stock floor and the same excess hypothesis.

The [finite searches and application to LRL](https://github.com/lcww1/turmite-field-atlas/tree/main/data/short-sweep/induction/seven/renewal/) remain external. In particular, the six-column premise, the test exhaustion, and the passage to periodic counts in a translating tail are separate arguments. Both build modes compare the [23-declaration report](renewal-axioms.txt). The implication does not preclude replenishment at higher rates.

## How the finite cases are checked

[Search.lean](Search.lean) reduces headings to a common frame by quarter turns. At an unseen site try every legal colour if the entry rectangle and all intervening positions permit it, and otherwise try only zero. At a previously seen site use its last write. If a nonzero would violate the radius restriction, that branch has no continuation. Exit closes a branch. Exhausted fuel returns false, so a timeout provides no proof. The theorem `checked` proves that success of this computation implies the barrier.

For r = 3, [split.py](split.py) suggests a partition into 1,607 subtrees. Lean checks them with `decide +kernel` and verifies 2,025 joins using [Split.lean](Split.lean). The root must have precisely the empty history and specified entry pose. The Python partitioner supplies no axiom or oracle. There are no imports from the external C++ searches.

## Reproduce

Use a full checkout, Python 3 and elan. The quick command checks the general proof and the smaller r = 2 base. The full run also verifies r = 3 and compares the [axioms](axioms.txt) of 15 declarations. It can take several minutes. Allow several GB of RAM per parallel job.

```sh
python3 -B studies/radius-induction/check.py --quick
python3 -B studies/radius-induction/check.py --jobs 2
```

The build uses Lean 4.34.1 and the archived sources from [coverage](../coverage/), [short powers](../short-powers/) and [return excursions](../return-excursions/). The union of the reported axioms is `propext`, `Classical.choice` and `Quot.sound`.
