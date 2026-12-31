# What the mirror redraw remembers · Lean proof guide

**31 December 2026 · Liam Welsh’s TurmiteLean research programme**

This note records what the new Lean project establishes beyond the finite proofs in the [published study](https://github.com/lcww1/turmite-lean/blob/16218515e6b8b1751f1eeb7dc305f1c4c11ea00d/studies/mirror-redraw/PAPER.md). The [build instructions](README.md#reproduce-both-studies) assemble the project from this repository. The main namespace is `TurmiteLean.Redraw.Probability`.

| Claim | Lean entry point | Status |
|---|---|---|
| Equality of the full pose laws exactly for equal bias and equal starting class | `physical_classification` in `Uniform.lean` | Proved |
| First and fifth move marginals suffice to identify the parameters | `inverse` in `PathLaw.lean`, composed with `physical_eq` | Proved |
| A fresh draw at an adaptively chosen mirror pair has the product law | `Policy.deferred` with `scan` and `reveal` | Proved |
| Every upper port has a finite mate, even after any finite edits | `Ports.Strip.edited_half_plane` in `Escape.lean` | Proved |
| Every home return is followed by another, almost surely, for shifted starts | `shifted` in `Recurrence.lean` | Proved |
| Almost-sure recurrence and arbitrarily late home times for every start | `recurrence` and `unbounded_returns` in `Recurrence.lean` | Proved |
| Infinite mean for laps 1, 3, 5, … at balance with a free start | `Ports.odd_infinite` in `Odd.lean` | Proved independently of nonpercolation |

## Model and identification

Take a nonconstant finite L/R word written in pair-aligned coordinates. The Lean word stores one letter per pair. Its physical colour wheel has twice as many slots. The offset `a` may be any valid uniform opening colour. An even offset is free and an odd offset is locked to its pair’s letter. In particular the usual shifted spelling starts at offset one after alignment. The connection between an external program’s input spelling and that coordinate convention remains a modelling convention.

The probability space uses an infinite independent sequence of rank vectors. Each vector has one independent uniform rank for every class. On the first encounter with a mirror pair in the current lap, only the rank for the requested class matters. `bin_spec` and `bin_nodup` check the exact list of eligible indices. Entries with the same turn are distinct colours. `actual` runs the published state transition including the draw counter. `physicalLaw` is its image measure on infinite sequences of positions **and** headings.

The free turn is distributed according to letter frequency. Locked ranks do not affect the pose history. After reducing to a common independent turn sequence, the pathwise coupling holds point by point. The converse reads the east-versus-west signal immediately after move one. A nondegenerate distribution identifies a free start and its bias. A point mass identifies the locked letter. In that case the first lap has four moves and the signal after move five supplies the bias. No return theorem is used here.

## Why the independent field is legitimate

The walk itself chooses which coordinates to query. A fresh address contains the time of the most recent return and the upper representative of the mirror pair. Stamps preclude a repeated address in the same lap. Different laps have different time coordinates. The proof assigns unused queries separate dummy addresses so that it needs no guarantee of a further draw or of a return.

`Adaptive.lean` proves that a policy with distinct addresses determined by previous answers reads an independent sequence. For every proposed finite sequence of answers, its event agrees with the cylinder for the corresponding fixed addresses. `Addresses.lean` proves the two policy requirements for the walk. `Fields.lean` proves that the frozen view is stable until the next return. These facts justify the field representation even on a hypothetical infinite excursion.

## Direct recurrence and the earlier grid comparison

[Why every mirror lap closes](PAPER.md) gives the direct proof. It uses a translation-invariant sum of the two checkerboard phases. Transport of crossing events, finite edits in a single row and parity exclude an escape. The proof handles countably many layers simultaneously.

The comparison library `GridComparison` preserves the earlier conditional proof of `Square.recurrence_on_grid`. Its `Square.Nonpercolation` argument is the classical square-grid bond theorem. The direct proof establishes recurrence without it. It does not establish that grid theorem itself.

`GridComparison.lean` proves the transfer. For offset 0 or 1 the vertex map takes (i,j) to (i+j+offset, i−j). A corner with integer label (x,y) is the paper’s point (x−1/2,y−1/2), so even label sum means odd physical sum. The two positive unit directions become rising and falling diagonals. The inverse bond map checks that each independent tile supplies exactly one bond to either chosen graph. The open event is the less likely turn, with either allowed at equality. `field_law` proves the product measure identity and `clusters` transfers finiteness to diagonal reachability.

In that earlier argument, at each step a tracked adjacent corner stays put or traverses an open diagonal. A finite cluster bounds the possible poses, and reversibility gives a return. A finite set of changes can connect only finitely many old clusters, starting from the original corner or endpoints of changed bonds. Use independent auxiliary tiles below the cut to obtain an upper exit. Discard those auxiliary tiles and close with the actual reflected lower half. The proof can apply the same reasoning simultaneously to all time layers. For a shifted start the exterior stays constant outside a finite set, which needs no random cluster estimate.

The recurrence predicate quantifies over every time at home and requires a **strictly later** home time. The initial pose is home. The lemma `unbounded` derives arbitrarily late returns. This argument requires no finite mean or independence between successive lap lengths.

## Infinite expectation without an exit assumption

In `Ports.lean` an undirected tile is labelled by its turn on vertical entry. At balance the checkerboard conversion preserves the independent field law. The proof starts by assuming the sum of the probabilities of no upper exit by step n is finite. Borel–Cantelli then forces exits, and its application to horizontally translated events eventually excludes partners across the cut from far to the left. This supplies the finiteness needed in the parity argument without invoking Harris.

Reversibility and uniqueness make the arcs into pairs. Moving the cut by one changes the crossing count by one in absolute value. The event that the truncated counts are eventually even is measurable and would be exchanged with its complement by every odd horizontal shift. Approximate this event by a cylinder. A sufficiently distant odd translate of the cylinder is independent of it. An event of probability one half cannot both have this approximation property and be disjoint from every odd translate up to null sets. This proves `Ports.slow_diverges`. Comparing the frozen upper path to the walk yields `Ports.first_infinite`.

`Gap m n` means lap m+1 starts and lasts more than n steps. The definition uses successive **first** positive returns. The extended nonnegative duration is the sum of these indicators over n. It is infinite on a started lap that never ends and zero for a lap that never starts. On recurrent paths this gives the usual duration. The zero convention makes the infinite-mean result stronger than an argument which simply assigns infinity to every missing lap.

For the restart, a sufficient event is that the first four turn tickets are all right. This has probability 1/16 at balance. The two four-step circuits reset the class field and stamps, and the independent suffix is fresh. The paper uses a larger event of probability 1/2. The Lean lower bound only needs a positive factor. Iteration gives infinite expectation at every odd lap index, with no conditioning on a null event. No claim is made about even laps or tail exponents.

## What was checked

The pinned toolchain is Lean 4.34.1. The local replay built all three roots, compared the list of named declarations and their axiom reports, and kernel-replayed the new modules against their imports. The audit covers **422 named declarations in 25 modules** across the probability and companion work, including definitions and generated helpers. It found only the standard dependencies `propext`, `Classical.choice` and `Quot.sound`, or no axioms. The separate [Nanoda audit](verification/README.md) checked the full set of exported dependencies of these entries and nine additional declarations for the companion example, 31,340 declarations in all. This covers the Mathlib terms used in the export. Neither the Python experiments nor any particular pseudorandom generator form part of the Lean theorems.

The main library also passed a clean standalone build without a copy of `GridComparison.lean`. The isolated kernel replay covered the 20 modules of `MirrorProbability`. The companion article has a separate verification boundary in its §7.
