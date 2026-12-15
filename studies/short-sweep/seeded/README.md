# Exponentially many cyclic turn orders for a seven-letter ant

For every n ≥ 0, **each of 168 + 64n and 216 + 64n** is the least positional period of at least **4ⁿ different cyclic turn orders** of `LLRLRRL` on finite prepared starts. The same theorem holds for `LLRLRRLL`, `LLRLRRLLL` and every nonempty cyclic palette whose repeated word begins `LLRLRRLLL`.

This is a kernel-checked lower bound. It gives no upper bound on the number of highways, no frequency on random fields and no assertion that any of these paths occurs from blank.

| n | First period | Second period | At least this many orders per period |
|---:|---:|---:|---:|
| 0 | 168 | 216 | 1 |
| 1 | 232 | 280 | 4 |
| 2 | 296 | 344 | 16 |
| 3 | 360 | 408 | 64 |
| 4 | 424 | 472 | 256 |
| 10 | 808 | 856 | 1,048,576 |

## Exact theorem

[Multiplicity.lean](Multiplicity.lean) proves `Diagonal.multiplicity` and the concrete instances `seven_many`, `eight_many` and `nine_many`. [Families.lean](Families.lean) separately proves the existence of every listed period without the counting argument.

[Many](DOrders.lean) supplies a decision list for every index in Fin (4ⁿ). Each is an [Order](DOrders.lean), with a single finite-support seed in the specified palette, translation of the pose at every physical time, repeated read colours, and no shorter eventual positional translation at any time. The list consists of the first period's **actual left and right decisions**. The proof identifies these decisions from the read script and transfers them to the reduced palette. Equality after any cyclic re-cut implies equality of indices.

A point (h,x) denotes the lattice point (x,h−x) in east and north coordinates. The ant starts at (0,0) facing south. It reads the old colour, turns, increments the cell cyclically and moves one lattice unit. The displacement per period is (−2,+2). Rotating the entire experiment by 180 degrees would give the north-facing version with opposite displacement. Turning lists forget translations and rigid rotations. This is a count of forward chronological orders, with no quotient by reversing time.

## Reproduce

Use the pinned Lean 4.34.1 toolchain with Std, in a fresh writable copy. [check.sh](check.sh) builds the proof and independently replays every module. [build.log](build.log) gives the recorded result. The reported axiom sets consist of propext, Classical.choice and Quot.sound.

```sh
bash check.sh
python3 -B generate.py --check
python3 -B generate_choices.py --check
```

The Python commands are optional. They recover the finite Lean tables from [graph.json](graph.json) and [pieces.csv](pieces.csv). The kernel checks the literal lists of events, the interfaces, costs and injectivity facts by reduction. No correctness hypothesis about either input file, graph completeness or generator output enters the theorem.

## How the proof works

### Physical dynamics and leastness

[DWalk](DWalk.lean) proves single-step movement, chronological read constraints, a finite initial field and translation indefinitely. For a site with at least one current or future departure, the initial raw count is the number of earlier visits from negative translated periods. The support is finite, bounded by the finite row data. [DPeriod](DPeriod.lean) reduces counts modulo the palette and proves that the colours being read repeat. A shorter eventual translation would have the same velocity, forcing displacement (−1,+1). Yet the ordered departures on height zero in the first period have x = 0, 0, 1, excluding −1.

The underlying walk proof adapts the [earlier diagonal-band construction](https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/highway). This proof uses a different word opening and independently adjustable clusters.

### Composing ordered excursions

[DPorts](DPorts.lean) records whole excursions by their exact entry and exit poses. Each row substitutes a complete chain of upper excursions into its gaps. [DRows](DRows.lean) verifies the ordered port lists and checks every row for both possible parity classes of the relative horizontal shift between its two clusters. Moving the right cluster farther east by any even amount preserves the order and parity tests of the read script. A common translation of both clusters is immaterial. The [scheme](DScheme.lean) and [finite data](DCounters.lean) give the simpler existence proof.

### Why the choices multiply

For n = 0 take one fixed walk in each series. For n = 1 take four checked walks in each. Thereafter use k ≥ 0 with n = 2 + 2k or 3 + 2k. Each path begins at a chosen prefix. One of the two available prefix lengths determines the period series. The outward blocks separate the two clusters by three cells at a time. Each inward block consumes one cell of separation. The cap is attached at zero separation.

| Block | Number used | Moves per block | Choices per block for a fixed incoming state |
|---|---:|---:|---:|
| Prefix | 1 | 109 or 157 | 4 |
| Outward | k | 32 | 2 |
| Middle for even n | 1 | 40 | 4 |
| Middle for odd n | 1 | 104 | 16 |
| Inward | 3k | 32 | 2 |
| Cap | 1 | 147 | 1 |

Use exactly one middle. The product is 4 × 2ᵏ × (4 or 16) × 2³ᵏ = 4ⁿ. The [choice data](DChoiceData.lean) use the middle routes with horizontal origin shift one. This retains eight internal routes for each target of the longer middle, sufficient for the lower bound. It does not formalise the larger count attainable by using routes of shift three as well. [DChecks](DChecks.lean) checks the interfaces, lengths and costs.

### Why two choices cannot encode the same order

[DCyclic](DCyclic.lean) proves that equal cyclic turns force the same complete trace for these canonical ground cuts. Re-cutting a periodic trace preserves displacement. Since a rotation carrying one re-cut trace to the other must preserve that nonzero displacement, the headings agree. Both traces have minimum height zero. The ground-line list 0, 0, 1, with the next copy starting at −2, rules out a proper internal cut.

Grouping the turns by diagonal height now suffices. [DSigns](DSigns.lean) proves that this list of per-row turn sequences is recoverable from the trace even after arbitrary ordered excursion insertions. [DDistinguish](DDistinguish.lean) checks every pair of options at every fixed incoming state. [DEnc](DEnc.lean) recovers all digits of the choice index from the row groups. [DRealize](DRealize.lean) constructs an actual physical trace for every index. Together these steps rule out collisions after cyclic shift, including for all unbounded values of k.
