# Why every mirror lap closes

**A direct half-plane proof in Lean · TurmiteLean · 31 December 2026 · Human review by Liam Welsh**

In the ideal mirror redraw, the ant almost surely returns home at arbitrarily late times. We prove this for any finite word containing both turns, with each letter doubled, from any uniform starting colour. For a free start with equal numbers of left and right turns, laps 1, 3, 5 and so on each have infinite mean duration, even though they all finish almost surely.

**The model.** Double each letter of a finite word $v$ to form the colour wheel. At each step the ant turns 90 degrees left or right according to the colour, advances that cell’s colour by one slot and moves one cell. Home means the origin facing north. A lap runs from home to the next strictly later visit in that same pose.

In each lap, on first touching a pair of cells reflected across $y=-1/2$, redraw the pair’s opening colour uniformly within its class. Even slots form the free class. Odd slots are locked and split into two classes by their turn. Numbering starts at zero, so a blank start at zero is free. A free draw turns right with probability $p$, the fraction of right turns in $v$. Lean uses this finite-word law. The half-plane argument below extends on paper to independent turns with any common real bias $0\lt p\lt 1$. It only needs positive probability for each turn.

The [published paper](https://github.com/lcww1/turmite-lean/blob/16218515e6b8b1751f1eeb7dc305f1c4c11ea00d/studies/mirror-redraw/PAPER.md#5-finite-laps-with-infinite-mean-length) obtains closure from Harris’s square-lattice nonpercolation theorem. Here we prove a sufficient exit statement directly. Every path entering through the bottom of a random half-plane leaves it in finite time, almost surely, even after arbitrary finite changes. The argument never needs a theorem about percolation in the full plane.

## 1. Ports and a stationary law

Cut the lattice between rows $-1$ and $0$. A port is the bottom edge of a tile in row zero. Label it by the integer column $i$. A path entering the upper half-plane from $i$ either leaves through another port, its **mate**, or never leaves. Call the second possibility an **escape**. Write $E_i$ for the event that $i$ escapes. Finite paths are measurable by finite tests. The existence of a finite mate is a countable union of such events.

The path uses a pairing of the four sides of each tile. A cell is even when the sum of its coordinates is even. A path starting at home enters even cells vertically and odd cells horizontally. To forget the orientation, label each tile by the turn it makes on *vertical* entry. On horizontal entry the turn for the same pairing is the opposite one. Reversing any finite path is now legitimate, including paths started at a port of the other parity.

Start with independent turns, each right with probability $p$. Flip the turn at each odd cell to get the vertical-entry labels. Their law is $\mu_0$, the image under `paint false`. These labels are independent, but their right-turn probabilities alternate between $p$ on even cells and $1-p$ on odd cells. Exchanging the roles of the parities gives $\mu_1$. A shift by one column or one row exchanges these two laws, even when the bias is unequal. Their sum $\mu=\mu_0+\mu_1$ has total mass two and is stationary under either shift. We use its mass directly. A null event for $\mu$ has zero probability in each phase.

**Finite changes.** If a property holds almost surely in a phase, it holds almost surely simultaneously after every finite change. To see this, replace one site by the corresponding site of an independent copy of the field. The resulting field has the same law. For almost every original field, almost every replacement works. Both values have positive probability, so both work. Iterate and intersect over the countably many finite lists of sites. This is why we can later handle a set of locks chosen by the walk’s own history.

In Lean, `Layers.lean` proves `shift_mp`, `up_mp`, `graft_mp`, `robust_plane` and `robust_paint`.

## 2. A crossing must be the last one

Regard the boundary between rows zero and one as a second line of ports. Write $H_n(i,j)$ for the event that the path from lower port $i$ crosses upwards through upper port $j$ at step $n$, before exiting through the lower boundary. Reversing from that upper port determines both the starting port and the elapsed time. The events $H_n(i,j)$ for fixed $j$ are therefore disjoint as $(i,n)$ varies.

For any measurable, translation-covariant events $F(i,j)$, reindexing the nonnegative sum gives

$$
 \sum_j \mu(F(0,j))=\sum_j \mu(F(-j,0))=\sum_i \mu(F(i,0)).
$$

If at most one source reaches each target, the sum on the right is the mass of the event that target zero is reached. We only need a union bound on the left. These facts constitute the transport estimate `flow`.

Apply the estimate at each time $n$ and sum over $n$. The disjointness just proved gives

$$
 \sum_n \mu\left(\bigcup_j H_n(0,j)\right)
 \le \sum_n \mu\left(\bigcup_i H_n(i,0)\right)
 \le 2.
$$

By the first Borel–Cantelli lemma almost surely only finitely many upward crossings occur on the path from port zero. No independence between these events is required. A vertical arrival in row zero takes exactly two further steps either to exit or to cross upwards. Consequently an escaping lower path must cross up at least once. If every upward crossing led to a finite upper arc, the path would return to row zero after each arc and have to cross up again. Its last crossing therefore enters an escaping upper port.

See `hit_unique` and `last_cross` in `Crossings.lean`, and `few` in `Transport.lean`. The common namespace for the strip lemmas is `TurmiteLean.Redraw.Probability.Ports.Strip`.

## 3. Every upper escape is reached from below

Let $E'_j$ denote escape in the half-plane starting at row one. Send a unit from $i$ to $j$ when the lower path reaches upper port $j$ pointing upwards and $E'_j$ holds. Almost every escaping lower source sends, and reversal again gives at most one source per target. Thus

$$
 \mu(E_0)\le
 \mu(\text{upper port zero receives})
 \le\mu(E'_0)=\mu(E_0).
$$

The last equality uses stationarity in the vertical direction. All masses are finite. The event of receiving is contained in the event of escaping, so the difference is null. By translation and countability, almost surely every escaping upper port, traced downwards into row zero, eventually reaches a lower port. The continuation may visit higher rows again before it exits. This is `onto`.

## 4. Eliminate odd separations one row at a time

Suppose two adjacent upper ports escape. Set the tile below the left port to L and the one below the right port to R. This cap connects the ports directly and leaves both upper escapes intact. By finite-change stability, the conclusion of §3 must still hold. Yet the downward continuation from either port now goes up the other escaping path and never reaches the lower boundary. This rules out adjacent escapes at row one almost surely. Vertical stationarity gives the same exclusion at row zero.

![Two tiles form a cap, while four tiles route upper escapes to a closer pair of lower ports.](strip.svg)

*The coloured arcs trace the paths used in the proof. The prescribed tiles also determine the pale arcs. L and R describe the turns on vertical entry. The upper configuration is untouched. On the right an upper gap of five becomes a lower gap of three.*

Suppose the gap is $2n+3$. Under the left port and its inward neighbour use two L tiles. Under the right port and its inward neighbour use two R tiles. These four cells are distinct, including when the gap is three. The two lower ports one column inwards now lead to the original escapes. Their gap is $2n+1$. If that gap is almost surely impossible, finite-change stability precludes the larger gap. Vertical stationarity identifies the law above the edited row with the original law.

Induction excludes every odd gap. Thus almost surely all escaping ports, if any, have the same parity. See `no_neighbours`, `step_down`, `separated_escapes` and `one_parity` in `Caps.lean`.

## 5. Eliminate the remaining parity

Every finite arc joins opposite parities. Translate its starting port to column zero and follow the checkerboard orientation to the exit. Reversal and uniqueness make the pairing symmetric and one-to-one.

Mark a column if some escaping port has its parity. When escapes exist, almost surely they share a parity. Every column of the other parity then has a finite mate, and that mate is marked. Send one unit along each finite arc towards its marked endpoint.

If column one is marked, column zero must send, outside the null event excluded in §4. Write $M_i$ for marking, $S_i$ for sending and $R_i$ for receiving. Stationarity gives the equality below, the transport estimate gives the middle inequality, and only marked columns receive.

$$
 \mu(M_0)=\mu(M_1)\le\mu(S_0)\le\mu(R_0)\le\mu(M_0).
$$

Since the mass is finite and $R_0$ is contained in $M_0$, column zero almost surely receives whenever it is marked. An escaping column zero would be marked but have no finite mate. Thus $\mu(E_0)=0$.

Translation and a countable intersection give every port a finite mate simultaneously in each phase. The theorem `edited_half_plane` also permits arbitrary finite changes of the original turn field. See `Escape.lean`.

## 6. Return to the redraw

For a free start, the frozen turn field `view` at a home time agrees on the upper half-plane with one of the independent layers except at finitely many cells. Only finitely many mirror pairs have been touched by that time. Both the layer and the changes may depend on the history.

The walk chooses which values it reads. The results in `Adaptive.lean`, `Addresses.lean` and `Fields.lean` justify the independent-layer representation even for these adaptive reads. Apply `edited_half_plane` to all countably many layers before inspecting the history. This is `safe_layers`. The layer selected by the walk need not be independent of the past.

Home has the required checkerboard orientation. By `follow_upper`, the finite upper path from port zero agrees with the frozen walk up to exit. Reflection fixes the starting edge and the downward crossing across the cut. The reflected lower field returns the path to its initial pose by retracing the reflected steps in reverse order. The view stays fixed until the next home visit, so this gives a return of the actual walk. For a locked start the exterior stays uniform outside a finite set, and the deterministic contour argument suffices.

The conclusion holds simultaneously at every home time. In Lean, `Both v` requires both turns to occur and `a < size v` specifies a valid uniform opening index. The measure `physicalLaw` records the positions and headings obtained by uniform draws within the requested colour classes. The recurrence theorem covers both free and locked starts.

**Finite laps with infinite mean.** For a free start (`tag v a = none`) and equal letter counts (`Balanced v`), `odd_infinite` in `Odd.lean` gives infinite expectation for `duration (2*m)`, which counts the steps of lap $2m+1$. Lean numbers laps from zero. The duration is zero if an earlier lap never finishes and the lap in question never starts. It is infinite if this lap starts and never finishes. The expectation proof is independent of recurrence. Recurrence ensures that both exceptional cases have probability zero. Together the theorems give almost surely finite odd laps with infinite mean. The mean of even-numbered laps remains open here.

## 7. Verification and credit

The main library `MirrorProbability` has no Harris hypothesis and imports no `GridComparison`. The latter preserves the earlier conditional route for comparison. The namespace `TurmiteLean.Redraw.Percolation` supplies deterministic geometry, including the reflection lemma in `Diagonals.lean`. The half-plane proof shares definitions with the mixing and expectation files. Its proof terms use neither the mixing result `no_stripes` nor the infinite-mean results.

The standalone check restates the return and expectation theorems, enforces the permitted axioms and checks that the comparison declarations are absent. A separate check imports the comparison and confirms that all three declarations exist. We also built and kernel-checked the 20 main modules with the comparison source absent.

With Lean 4.34.1 and pinned Mathlib, the combined project audit covers 422 named declarations, including definitions and generated helpers. Nanoda independently checked their exported terms, nine further declarations for the companion example and all their dependencies, 31,340 declarations in total. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. This check concerns the exported proofs. It does not establish that the physical model matches any particular simulation.

This work follows Liam Welsh’s TurmiteLean project and [rayhandestian’s slow-ants](https://github.com/rayhandestian/slow-ants/blob/ed18b385fee8495b467977a8d4aef97cc1b038a5/docs/mirror.md). Claude Code proposed the last-crossing and saturation argument. Google Gemini examined it and suggested reducing the problem to a single pair of escapes. Codex developed the one-row induction, parity transport and Lean implementation. Claude Code and Google Gemini independently reviewed the half-plane argument and selected Lean sources. Their reports prompted the scope and verification clarifications above. Liam Welsh reviewed this paper and approved it for publication on 31 December 2026. [Proofs and replay](README.md) · [Nanoda verification](verification/README.md)
