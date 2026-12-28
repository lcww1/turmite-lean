# How often does an LLRRL excursion set a radius record?

Liam Welsh (lcww1) · 28 December 2026 · Lean formalisation prepared with OpenAI Codex

**The number of intervals from the home face that raise the site record is at most 4,564 (1 + ⌊log₂ T⌋) + 27,715 through T moves**, for T ≥ 1. This holds for the literal blank LLRRL walk. The bound includes a possible unfinished interval. A single interval can gain several levels. **The logarithmic upper bound for the radius itself remains open.**

[Literal definitions and theorems](src/LiteralCuts.lean) · [Excursion argument](src/Excursions.lean) · [Axiom reports](axioms.txt) · [Replay](#replay)

## What counts as an interval

Start at the origin facing north on the infinite zero lattice. Read the old colour, turn according to LLRRL, increment modulo five, then step. Use east and north as positive coordinates. Let R(T) be the greatest absolute coordinate of the head from time zero through the landing at T. Before the next turn, the active face at (x,y) with incoming heading d has index

> (x + [d is south or west], y + [d is east or south]).

Let D(t) be the maximum norm of that face index. For a nonnegative integer r, cut at every time t with D(t) ≤ r, including zero. Consecutive cuts s and t enclose an interval with gain R(t) − R(s). Include the interval from the last cut to T if it is unfinished. Nᵣ(T) counts intervals with positive gain.

A move that stays on the home face can count. In particular, the first move raises the record to one while the face stays at home. Counting only departures followed by returns would miss this case. An interval gaining five levels still contributes just one to Nᵣ.

The [literal walker](src/Atlas.lean) stores colours modulo five. The [internal walker](src/Plane.lean) uses a reflected coordinate system and a clock starting at phase one. [Reflection](src/Reflect.lean) and [Layer.literalMax](src/Layer.lean) identify the trajectory and site record. [LiteralCuts.dist_eq, count_eq and extra_eq](src/LiteralCuts.lean) transport the face distance, interval count and excess back to the literal walk for every time. No finite paint assumption is used to realise the shifted background.

## Why the number of successful intervals is small

Write W = 28 (1 + ⌊log₂ T⌋). The proof uses Lean's integer base-two logarithm, with Nat.log2 0 = 0.

1. Fix w ≥ W and r ≤ w + 1. Eight squares of radius w cover the site annulus from w + 1 through 3w + 1 in the maximum norm. Their centres are the nonzero pairs of coordinates from {−(2w + 1), 0, 2w + 1}. Each centre is farther than w + W from the origin. The [local traffic bound](src/Band.lean) limits each square to J(w) = 80w² + 6,320w + 249,690 switches through time T.
2. Measure progress across the annulus by clamping D(t) − (w + 1) to the range from zero to 2w. Each unit of change requires a switch in the annulus. A completed interval that raises the record to at least 3w + 2 must cross out and back, costing at least 4w. At most 3w + 1 smaller successful intervals and one unfinished interval can escape that charge. [Excursions.account](src/Excursions.lean) proves the accounting by induction.
3. Thus 4w Nᵣ(T) ≤ 4w (3w + 2) + 8 J(w). Taking w = max(W + 56, r) gives **Nᵣ(T) ≤ 163 max(W + 56, r) + 18,587**. At r = 0 this is the stated home bound.

The proof uses the local estimate independently of the [completed-trip matching criterion](../completed-trips/). It needs no empirical assignments or assumption about the frequency of returns.

## What would prove logarithmic radius growth?

For any natural a, let E be the sum of max(gain − a, 0) over the intervals, including the unfinished one. [LiteralCuts.levels](src/LiteralCuts.lean) gives R(T) ≤ a Nᵣ(T) + E. In particular a bounded mean gain with a fixed additive allowance at home would suffice.

There is a weaker target. For naturals a, b and r suppose

> 652 a r ≤ R(T) and 2E ≤ R(T) + b.

Then [LiteralCuts.conditional](src/LiteralCuts.lean) gives

> R(T) ≤ 2a (4,564 (1 + ⌊log₂ T⌋) + 37,174) + 2b.

As a mathematical consequence, for a fixed positive a one may take r = ⌊R(T)/(652a)⌋. Proving the excess inequality with fixed constants at all sufficiently large first record times would suffice. For an arbitrary later time use the first attainment of its record and monotonicity of the time bound. The choice of r and the argument about first attainments are deductions here. The kernel statement takes the two displayed inequalities at the specified time. The excess hypothesis remains unproved.

## Replay

From a clean checkout, use Python 3.10 or later and elan with Lean 4.37.0.

~~~sh
python3 -B studies/record-excursions/check.py
~~~

The script compares the [source digests](SHA256SUMS), creates a temporary Lake project, builds the literal theorem and its dependencies, compares 70 axiom reports and checks that leanchecker replays exactly the 27 listed source modules. All sources are included. The only library dependency is Lean’s standard library. The [verification log](verification.txt) records the release check. The main repository build uses a separate toolchain.

## Provenance

The proof extends the local argument in [Josh Miller's RRRLL logarithmic growth project](https://github.com/josh150/rrrll-logarithmic-growth/tree/a113641a1e73fc54e25b547cce4722e2f3e37c6a). The local development generalises the clock, adapts the crossing estimates, and proves the record interval bound for LLRRL. Miller's [licence](src/LICENSE) and [notice](src/NOTICE) accompany the sources. The study includes the 26 Lean modules needed by the excursion argument and the literal statement in LiteralCuts. It uses no data from the separate finite searches.

The [finite local checks](src/Check.lean) in [Root0](src/Root0.lean) and [Root1](src/Root1.lean) are kernel proofs used by the traffic bound. They enumerate local states. No long trajectory is evaluated as a premise. The 26 modules are retained intact, including two elementary accounting lemmas at the end of Excursions. Neither the external shell searches nor a conclusion about their success is part of the theorem.

The [upstream authorship notes](https://github.com/josh150/rrrll-logarithmic-growth/blob/a113641a1e73fc54e25b547cce4722e2f3e37c6a/README.md) and [formalisation record](https://github.com/josh150/rrrll-logarithmic-growth/blob/a113641a1e73fc54e25b547cce4722e2f3e37c6a/formalization.yaml) identify the original material. The notice in src applies to that material. Liam Welsh’s original additions, including the excursion proof and the literal cut correspondence, follow the repository’s [reuse terms](../../REUSE.md) and [MIT licence for proof scripts](../../LICENSE).
