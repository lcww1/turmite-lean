# Milestone C2 specification and preliminary mathematical audit

2026-10-11. Written before C2 Lean implementation.

## Sources, baseline and convention

Read AGENTS.md and inspected the current A/B1/B2/C1 specifications, reports and relevant matching, extraction, reconstruction, unaffected-component, cardinality and support interfaces. Read-only references inspected: MECHANISM §12gd D1/A4, §12gj v2 §0/S1/S2(iii), §12gk, §12gl, §12gm §0/P2/P2′ and the later §12gn correction; THEOREM Step 2; referee3 blind derivation §§1–2 and corrected report §§2/4(5)/6. The corrected cell-side half-edge convention governs: distinct boundary labels, empty segments retained as S-edges, and parallel S/R edges retained. No midpoint-port/internal-cycle correction is used.

The baseline is independently checked with the existing complete verification script before modifying mathematical sources; its log is saved as milestone_C2_baseline_verification.txt. C1's recorded 1,198 constants / 548 named signatures / 28 source files / 27 Lake jobs will be compared with that result.

## One operation and the neutral-case gate

A local surgery switches one physical tile at one integer cell: both old internal arcs are removed and both complementary physical arcs are inserted simultaneously. It is one cell switch, not one transposition on the full four-port set. The two tile states are NE/SW and NW/SE; the crossing pairing N/S,E/W is never a tile.

A simultaneous two-pair switch is **not** necessarily ±1 in an arbitrary matching system. Explicit abstract counterexample on N,E,S,W: external matching N/S,E/W; internal matching N/E,S/W before and N/W,S/E after. Both unions are single four-cycles, so the component count stays one. This example must be kernel checked and identified as abstract, not a Truchet tiling.

The final manuscript corrects precisely this gap. MECHANISM §12gm §0 and P2′, with §12gn, use the checkerboard entry/exit bipartition: vertical side labels are entries at even cells and horizontal labels at odd cells. An internal arc and an external crossing each exchange entry/exit; the frozen two-step product preserves it. Consequently an extracted segment pairs opposite entry/exit labels. For a singleton exchanged cell, its four-side segment matching can therefore be only one of the two physical pairings, never the crossing pairing. Comparing this residual matching with the current tile yields exactly two cases:

- Residual matching equals the current tile: two old local affected curves become one; **join**.
- Residual matching equals the switched tile: one old local affected curve becomes two; **split**.

Equivalently, a split occurs iff the cell's two opposite entry sides lie in one current curve; a join occurs iff they lie in different curves. This is a topological criterion, independent of numerical count changes. The entry/exit facts, the two possibilities and their counts are proof obligations, not hypotheses. No neutral Truchet case is expected or assumed away. If this classification fails, stop for review with a counterexample. The inspected corrected sources and these finite patterns reveal no conflict requiring a revised manuscript statement.

## Sequential tilings and the fixed affected universe

An order is a distinct list with membership exactly F. Stage k switches precisely its first k cells in the old configuration T. The initial stage is T and the final stage is F.switchConfiguration T. Outside F every stage agrees with T. Consecutive stages differ by the single actual physical switch at the next listed cell; each F-cell appears exactly once.

At every stage count **all curve classes meeting the full set F**. Do not count just the prefix, all curves in the infinite lattice, historical visits, Born° or an origin-adjusted population. Use the fixed S extracted from T,F and termination. Its other matching is the actual current tile pairing at every F-cell, including old pairings at cells not yet switched. Its initial pairing is T's old local matching; its final pairing is B1's R.

The fixed-F intermediate reconstruction must be proved. Planned route: prove first-return extraction is invariant under changes confined to F. For any current U agreeing with T outside F, unswitch U on F, apply B2 to that old configuration, and prove its extracted S equals the original S and its repaired local matching equals U's actual local matching. This is a verified reduction to B2, not an assumed extension. It also derives finite intermediate affected classes and, where needed for singleton extraction, finite support/half-edge traces using C1. No finiteness of unaffected curves is required.

## Cardinality, local classification and ledger

Counts are natural numbers with HasCardinality certificates for actual fixed-F affected curve classes (equivalently their proved skeleton quotient). Establish finiteness first. To analyse a switch at x in F, partition the full affected population into curves meeting x and curves avoiding x. The latter populations correspond under B2's unaffected preservation; the former have the proved local counts 2→1 or 1→2. Cardinality additivity then gives the actual full-F count change.

Define joinCount and splitCount by the independent local connectivity criterion at each stage, never by the desired telescoping equation. Use productPermutation or fully qualified AlternatingGraph.Q for S∘R; the split count is never named Q in code.

For initialCount A and finalCount B, prove first B + joinCount = A + splitCount in natural numbers. Then prove the integer identity (joinCount : Int) − splitCount = A − B. Also prove joinCount + splitCount = |F| after ruling out neutral cases geometrically. This separately justifies the stronger independence of individual join/split totals; the difference alone follows from endpoints and does not justify that stronger claim by itself.

Orders of the same F have equal actual initial/final populations, hence equal counts and equal join-minus-split. Seek different orders whose per-cell event types change, even though their totals agree. Candidate: old configuration single.switchConfiguration blank, full F={(0,0),(1,0)}. Origin-first should give counts 2→3→2 (split, join); neighbour-first should give 2→1→2 (join, split). These values remain proof obligations until kernel checked.

## Hypotheses and deliverables

The main inputs remain old T, finite F and B1 Terminates T F. Checkerboard orientation and local ±1 are derived from the existing geometry; closure of every curve, finite rotor support, planarity/Jordan embeddings, origin identification and LLRR dynamics are not additional assumptions. Generic auxiliary finite-cardinality lemmas may state ordinary finiteness explicitly.

Reuse the six geometric examples: empty, singleton, adjacent with empty segment, separated, disconnected clusters and shared S/R. Prove exact intermediate counts and endpoint ledger, not merely assigned abstract decorations. Include the abstract neutral warning and two orders of the same genuine tiling/set.

Create completed Lean modules, C2 report with exact signatures/assumptions/classification/counts and dependency diagram, updated README/imports and reproducible verification evidence. Compile substantial modules directly and run Lake/full verification; permit only standard Lean foundations. Preserve all previous theorem sources and names. C1 is used only for derived affected support where needed. Do not begin interval factorisation, continuous geometry, dynamics, population identities or scaling.

## Post-implementation resolution

The baseline reproduced all four recorded C1 totals. The planned intermediate bridge, entry/exit exclusion, singleton classification, full-F partition, ledger and order-independence proofs compile. Exact geometric traces confirm the candidate two-order example. The abstract neutral warning also compiles; actual Truchet neutral switches are excluded by a derived theorem, without any additional mathematical assumption. See milestone_C2_report.md and the complete verification evidence for final status.
