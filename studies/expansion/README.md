# Discovery rates for three expanding squares

Liam Welsh (lcww1) · 28 December 2026 · Lean formalisation prepared with OpenAI Codex

**From blank, the ants below discover new sites at limiting rates 1/12, 1/10 and 1/2.** The [joint theorem](Limits.lean) also gives the growth constant for each maximum radius. Both limits hold through every physical time, including the moves between completed circuits.

Let A(t) count distinct head positions at times 0 through t, including the initial site and the final landing. Let R(t) be the largest absolute coordinate encountered over the same interval. The start is at (0, 0) facing north on the infinite zero lattice. East and north are positive. Each move reads the old colour, turns, increments the colour modulo the word length and steps one cell.

| Exact word | A(t)/t tends to | R(t)²/t tends to | First circuit starts at | Physical moves in circuit n, from n = 0 |
|---|---:|---:|---:|---:|
| [LLLLLRLL](SquareA.lean) | 1/12 | 1/48 | 11,882 | 2,972 + 384n |
| [LLLLRLLL](SquareB.lean) | 1/10 | 1/40 | 13,974 | 2,836 + 320n |
| [LRRRLLLR](SquareC.lean) | 1/2 | 1/8 | 448,386 | 1,122 + 16n |

The first circuit here means the first one used by the proof. No minimal onset is claimed. The limits imply linear discovery and square-root growth of maximum radius. The third walk discovers about one new site per two physical moves in the long run. No bound on individual gaps between discoveries follows from the rate alone.

## What the same verifier proves elsewhere

* **[Westward strip](Strip.lean)**. For `LLRRLRLL`, the [blank-start theorem](StripBlank.lean) gives x(t)²/t → 1/8 for the current horizontal coordinate. In stage n the head satisfies 159 + 2n ≤ −x(t) < 169 + 2n. The cut is at move 6,572,617 and the duration is 2,568 + 64n. This argument gives neither a discovery rate nor a bound for the other coordinate.
* **[Three-phase sweeper](Triples.lean)**. In the prepared `RLRLLL` model the bulk index k is arbitrary. The proof advances three phases at once, adding three to k and shifting the reference corner by (−9, −3) in the model's coordinates. The duration of stage n is 3,034 + 72k + 216n. The prepared result applies to each matching plane and to the ideal plane.
* **Reflected sweeper from blank**. For `LRLRRR`, `Sweeper.Triples.conditional` requires `entrance (runLR 12676478447 blankLR)`. The head must be at (1,870, 1,057) facing east with the matching mirrored Good window on the full constrained half-plane. Under that assumption x equals 1,870 + 9j at moves 12,676,478,447 + j(10,630 + 108j). The [external entrance evidence](../short-exclusions/README.md#a-column-sweeper) stays outside Lean. This study proves no discovery rate for this geometry.

Each transition rules out eventual translation of its sampled coordinate, even with zero drift in that coordinate. This excludes a translating highway, subject to the stated entrance conditions. The earlier [five exclusions](../short-exclusions/) already supply that classification. The additions here are the common proof interface, the finite square coverage test and the all-time quantitative results.

## How to use the verifier

[Expansion.lean](Expansion.lean) has no dependency beyond Lean's standard library. Instantiate a law with cut T, positive coefficients a and b, and coordinate data x and d with d nonzero. Supply the coordinate X of the physical walk and a predicate Ready(n,t) describing a stage at time t. An `Expansion.Certificate` checks three obligations.

1. Ready(0,T) holds on the specified start.
2. At **any** time satisfying Ready(n,t), the physical run reaches Ready(n+1,t+a+b+2bn).
3. Ready(n,t) implies X(t) = x + dn.

Induction gives the clock T + n(a + bn). Three late samples spaced by a proposed period in the stage index rule out translation by taking a second difference. The proof uses each geometry's own local replay and tape invariant. A user still has to construct that invariant and prove the transition. The verifier does not search for circuits.

For rates, [Rates.lean](Rates.lean) supplies a separate squeeze theorem. If an observable F lies between m(sn)² − H and m(sn+c)² throughout each stage, its limiting ratio to elapsed time is ms²/b. The theorem locates the stage containing each sufficiently late time. `Rate F a d` uses integer inequalities equivalent for positive t and k to

$$
\left|\frac{F(t)}{t}-\frac{a}{d}\right|\leq\frac{1}{kd}.
$$

The denominator must be positive. For every precision k the inequalities must hold for all t beyond some threshold. [Limits.lean](Limits.lean) gives the reduced fractions with a common threshold for both observables of each word.

## Why the squares fill

1. [History](History.lean) proves that positive raw counters identify previous departures. Projection onto the cyclic colours preserves the head at every time. A zero physical colour may hide arbitrarily many visits. The list used for area includes each physical head position once.
2. [Shell](Shell.lean) transports a second invariant alongside the motion checker. In the reference band, a site counts as covered if its entrance counter is positive, or if it belongs to the checked motion mask and its exit counter is positive. Outside the mask, an exit numeral alone gives no evidence.
3. [CheckCover](CheckCover.lean) tests two finite conditions. Every cell about to enter the growing inner rectangle must be covered. Every one-step image of an exterior cell with positive entrance count must also be covered. The second condition carries the history across successive copies. Unique preimages in the earlier strip geometry then give coverage of the entire swallowed region outside the fixed initial hole. The test uses kernel decisions on groups of rows.
4. [Bounds](Bounds.lean) counts sites in half-open boxes. During stage n, a square of side 2sn is covered except possibly for a fixed initial box. All visited sites fit inside a square of side 2(sn+c), including the transient before the first cut. The sampled northern coordinate gives the lower bound sn for the running radius. Here s is 2, 2 and 1 respectively. This yields area coefficient 4s² and squared-radius coefficient s² against the same quadratic clock.

## Replay

Use a complete checkout at the revision in the [verification register](../verification/studies.csv). From its root, with Python 3.10+, elan, Lean 4.34.1 and 4.35.0 and a C++17 compiler, run

```sh
(cd studies/expansion && shasum -a 256 -c SHA256SUMS)
python3 -B studies/expansion/check.py
```

The driver builds in fresh temporary directories. Use `--only squares`, `--only strip` or `--only sweep` to select a model and `--jobs 1` to reduce concurrency. The long strip entrance regenerates 161 groups of Lean proofs, so allow substantial time. With `--skip-west-entrance` only the conditional strip results are checked. No C++ compiler is needed for this shorter run. The sweeper fetches the sources pinned by the [original manifest](../short-exclusions/sweeper/sweeper.sha256). Pass `--sweeper-sources DIR` to use a local copy of those files. Each digest is checked before use.

* Lean 4.34.1 checks the [38 square reports](SquaresAudit.txt), [three strip reports](StripAudit.txt) and [four blank strip reports](BlankAudit.txt). The [square audit](SquaresAudit.lean) rejects a zeroed exit tape and an incorrect first duration. It also proves that shifting the right turn to the first symbol changes the first landing.
* Lean 4.35.0 checks [five sweeper reports](SweepAudit.txt). All 50 reports use only standard Lean axioms. The same Expansion source is compiled under both toolchains.
* The driver checks the names emitted by leanchecker. It replays 47 square modules, seven modules for the strip including the entrance join, and four for the sweeper. The strip and sweeper replays use their imported environments. They do not recursively audit every older dependency.

For the release check the square sources were rebuilt from scratch and replayed. The long West entrance used the optional `--trusted-west-cache DIR` mode. All 161 regenerated group sources and the full trace matched the local archive. During this run, fresh objects for the first 20 groups (G000 through G019) also matched the cached objects byte for byte. The remaining objects were trusted. The joins and conclusion were rebuilt. This mode trusts your own compiled group objects after comparing sources. Matching source files alone cannot authenticate compiled objects. Omit this option to rebuild every group. No proof object, simulation trace or generated entrance is included in this directory.

## Sources and scope

The square and strip inputs come from this repository's [short exclusions](../short-exclusions/) and [growing strips](../coverage/TurmiteLean/Highways/GrowingStrips/). The second-difference calculation adapts [Pumping.lean](../short-exclusions/squares/Pumping.lean). The private cycle and prefix lemmas used in Strip are reproduced from [West](../short-exclusions/west/West.lean) and [Certificate](../coverage/TurmiteLean/Highways/GrowingStrips/Certificate.lean). The square circuits originate in the [Field Atlas](https://github.com/lcww1/turmite-field-atlas/tree/e5c1cdc1e8bb6b20c71a4b86edc1cf9a3ac46925/data/short-sweep/eight-trillion/squares).

The three-phase proof applies [T. S. McNamara’s transition theorem](https://github.com/timClicks/turmite-autoresearch/tree/9f933d66bcbdf405a81095a7c95a655773cf95b4/experiments/archive/2026-10-rlrlll-macro-transition/lean) and the [existing mirror map](../short-exclusions/sweeper/Exclusion.lean). The checker fetches the files separately from the [lcww1 mirror](https://github.com/lcww1/turmite-autoresearch/tree/9f933d66bcbdf405a81095a7c95a655773cf95b4/experiments/archive/2026-10-rlrlll-macro-transition/lean) at the same commit. See the [sweeper attribution](../sweeper/ATTRIBUTION.md).

The quantitative blank results concern the literal words in the displayed phases. They make no claim about arbitrary finite seeds, cyclic shifts or unrelated late-switching rules.
