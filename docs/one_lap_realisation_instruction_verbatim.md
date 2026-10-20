# Lean one-lap realisation milestone — the author's instruction (verbatim)

Received 2026-10-20 at 23:18 BST by the clock (recorded here inside turmite-lean; the vant-hunts living record is read-only under this assignment).

---

Prove the conditional one-lap realisation theorem in Lean: under finite-origin-curve and H1 hypotheses, the actual L²R² walker follows its initial frozen origin curve for exactly one traversal, reaches its first positive return, and realises the existing abstract lap updates.
Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed parity milestone is commit `d15cbfc`. Preserve intervening work and pre-existing changes; do not reset, stash, clean, amend earlier commits or push. Use a dedicated branch.
All writes, build outputs, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including their Git metadata.
Read as references:

* THEOREM.md conventions and Steps 1, 2 and 6.
* M7_PARITY_REDUCTION.md version 4.
* The existing Parity modules and `docs/parity_certificate_report.md`.
* Relevant lattice, orientation, alternating-cycle and finite-component definitions.

Preserve existing definitions and theorem meanings. Add new modules and dedicated verification evidence.

1. State the conditional theorem precisely.

Let σ be the initial symbol field, with the head at `(0, N)`, represented by `axisEdge` under the existing half-edge convention.
Use these mathematical hypotheses:

* The origin component of `tiling σ` is finite, expressed through the existing finite-carrier machinery or a proved equivalent formulation.
* H1 at this initial configuration:

```
∀ x, visitCount σ x = 2 → parity (σ x) = 0.
```

The main theorem must not require a certificate, block alignment, reachability or reflection symmetry. Identify any additional representation conditions explicitly and justify their necessity.
Prove that there exists a positive length L such that:

* The walker’s first L steps follow one complete directed traversal of the initial frozen origin curve.
* Its head returns to `(0, N)` at L.
* No time n with `0 < n < L` has that head.
* Its final symbol field is `lapSymbols σ`.
* Its final visited set is `lapVisited σ V`.
* Its final physical-edge counters are `lapCounters σ t`.

Here V and t describe the initial visited set and counters. State clearly which conditions on them are needed for their interpretation; avoid unnecessary hypotheses for the update equalities themselves.
“Return” means return of the head, not equality of the entire updated state.

2. Define actual microscopic dynamics independently.

Define the genuine one-step rule from the manuscript:

* Read the current symbol at the current cell.
* Turn left or right according to that symbol’s rotor.
* Increment that cell’s symbol modulo 4.
* Move one cell in the new heading.

Define finite execution by iterating this step. Do not define execution through `lapSymbols`, `visitCount`, a predetermined origin-curve itinerary or a supplied “valid lap” witness.
An incoming-half-edge representation is acceptable, provided you prove its correspondence with the ordinary turn–increment–move rule. Establish preservation of the checkerboard arrival class and the relationship with the existing tile pairing. Check the composition order of the existing frozen step explicitly.
Define visitedness and physical-edge counter updates from individual steps. Both half-edge representatives of a physical edge must receive consistent crossing increments. Count the edge crossed by each move; do not count the initial incoming axis edge as an additional crossing at time zero.

3. Derive the finite frozen itinerary.

From finite origin-component membership, derive a positive minimal period for the directed frozen orbit starting at `axisEdge`.
Distinguish:

* Half-edge representatives.
* Physical edges.
* Tile arcs.
* The directed entry-side orbit.

Do not assume that the entire undirected component is one orbit of the two-matching step. Use the existing orbit decomposition and orientation results to prove that the chosen directed orbit traverses every relevant arc exactly once.
Establish the counting facts required later:

* Each cell occurs zero, one or two times.
* Its total occurrence count is `visitCount σ x`.
* Each physical edge of the origin curve is crossed exactly once.
* The axis return occurs only at the end of the minimal period.

Any itinerary structure must contain primitive geometric data whose existence is proved. It must not assume the dynamical realisation theorem.

4. Prove realisation by prefix induction.

Prove a prefix invariant connecting the actual walker to the frozen itinerary. Include:

* The current head.
* Each cell’s symbol as its initial symbol plus its number of previous visits.
* The visited-set update.
* Crossing counters derived from the moves already taken.

At the next itinerary cell, show that the number of previous visits is either zero or one. In the second case, the cell is doubly passed by the frozen curve, so H1 makes its initial symbol even. Derive that one increment preserves its rotor. Thus the actual next move agrees with the frozen move.
Use this argument to prove the whole traversal, first-return property and final update equalities. Explain the axis-edge endpoint convention explicitly.
A small corollary deriving H1 from an existing `Certificate` is permitted. Keep the principal theorem independent of certificate existence.

5. Verify and report.

Use the current toolchain and standard library. Compile substantial results as required by AGENTS.md, build the new module root, and run a dedicated kernel dependency audit and the relevant preservation checks.
No sorry, admit, project-specific unproved axioms, native_decide or equivalent proof bypasses in final deliverables.
Deliver:

* The new Lean modules and minimal build integration.
* Exact theorem statements and assumptions.
* A correspondence report distinguishing definitions, geometric results, actual dynamics and remaining bridges.
* Build, preservation and kernel-audit evidence.

Do not claim more than the theorem proves. In particular, finite origin curves remain a hypothesis: this assignment does not prove finite-support closure, recurrence from block-aligned starts, or the identification of certificates with actual history at every return.
Do not expand into M6 decision-domain extraction, the twin theorem, the anchor algorithm, residual elimination on R or Addendum 4.
No empirical execution is authorised: no simulation, walker experiment, validator, preflight, replay, witness generation, benchmark, binary dump read or witness-statistic recomputation. Defining dynamics and proving execution theorems in Lean is authorised; evaluating sample trajectories is outside scope.
Preserve every frozen M6 file and all M7 manuscripts, records and archives. Do not append to the protected research living record.
Commit only explicit authorised Lean paths on the dedicated branch; do not push. Finish with the commit hash, exact conditional theorem, verification results and remaining assumptions. If a proof obstruction remains, report it precisely and preserve compiling partial results without weakening definitions silently. Stop there.
