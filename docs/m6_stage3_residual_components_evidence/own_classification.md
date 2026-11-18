# Blind classification of the stage-3 candidate components (milestone m6-stage3-residual-components)

Written by the Claude Opus 5.5 subagent BEFORE the sealed directory was listed or opened. Working note, not the
report. Sources: the repository's definitions and the kernel-checked stage-0-3 results (BlankEarlyStages.lean,
Stage3Witness.lean at commit 84de24ee), by hand, and the scratch evaluation A/own_eval.lean (round R2, output
A/own_eval.out; round R1 failed, F1, kept as own_eval_r1.*). Notation: sigma3 := lapIter 3 blank,
V3 := visitedIter 3 blank emptyVisited, T3 := tiling sigma3, K(p) := the complete component of p in T3 (the set of
half-edges q with T3.CurveConnected p q). Cells (x, y); neighbour north = (x, y + 1), east = (x + 1, y).

What I already knew before this note (disclosure): the brief names the three new modules, one of them
`AllLeftLoops.lean` ("a general lemma about the all-left configuration"), so it told me that the all-left
configuration is relevant to the stage-3 tiling; the docstring of `blankStage3` (BlankEarlyStages.lean:49) says
"every rotor `left`"; the commission's verdict options A/B/C and its example "if every candidate already fails
all-oddness, prove that directly"; the previous report's facts (stages 0-3, the ring as the twelve witnesses).
The brief does NOT state the components, V3, the corner cells, the verdict or any fixed statement. Nothing below
was taken from the sealed inputs (not yet listed) or from the previous milestone's blind-pass files (not opened).

## (a) The exact target

For a half-edge p, Target(p) is the conjunction of the commission's (a)-(e), with the repository's predicates:

- (a) `StageAnchorFree sigma3 V3 p` (ComponentToggle.lean:346):
  `forall (w : Cell) (s : Side), T3.CurveConnected p <w, s> ->`
  `V3 w = true /\ not GammaCell sigma3 w /\ not GammaCell (lapSymbols sigma3) w /\ not CompanionCell (lapSymbols sigma3) w`.
  Its four conjuncts, for every cell w carrying a half-edge of K(p):
  1. `V3 w = true` — visited at stage 3: a STAGE-3 statement;
  2. `not GammaCell sigma3 w` — off Gamma_3 (no side of w on the origin component of T3), through EITHER arc: a
     STAGE-3 statement;
  3. `not GammaCell (lapSymbols sigma3) w` — off Gamma_4: LOOKAHEAD (needs the field after lap 3);
  4. `not CompanionCell (lapSymbols sigma3) w` — off the companions attached by lap 4 (the lap of
     `lapSymbols sigma3`): LOOKAHEAD.
  Conjuncts 3 and 4 refer to `lapSymbols sigma3`; they are not exclusion from Gamma_3 and are NOT evaluated here.
- (b) `not MeetsLine T3 p` (AxisIncidence.lean:48): no half-edge q of K(p) is `OnMirrorLine` ((midpoint q).2 = -1).
- (c) `forall q, T3.CurveConnected p q -> AboveLine q` (AxisEdges.lean:219: 0 <= q.cell.2).
- (d) `forall w s, T3.CurveConnected p <w, s> -> parity (sigma3 w) = 1` (every cell carrying a half-edge of K(p)).
- (e) `forall w s, T3.CurveConnected p <w, s> -> not IsCornerCell V3 w` (CornerCells.lean:28).

Correspondence: (a) = Occ.1, (b) = Occ.2, (c) = Occ.3, (d) = Occ.4, (e) = Occ.5 of
docs/m6_all_odd_residual_occurrence_report.md §1 at r = 3 (odd).

## (b) The stage-3 tiling and the form of its components

`lapIter_three_blank` gives sigma3 = blankStage3 (1 on blankRing, 0 elsewhere). Both values have rotor `left`
(`rotorOf a = left` iff a.val < 2). Hence T3 c = Tile.ofRotor (oddColour c) left = allLeft c for EVERY cell c
(funext; case on membership: both branches give `left`), i.e. T3 = allLeft (FiniteSupport.lean:41). Scratch E1:
agreement on the box [-6, 5]^2 (a sanity check, not the proof).

Components of allLeft: by `allLeft_power_four` (FiniteSupport.lean:66) the frozen step Q has period 4 at every
half-edge; by `connected_iff_two_orbits` (OrbitCorrespondence.lean:153) and `orbit_iff_period_representatives`
(FiniteCycles.lean:72) the component of p is EXACTLY the eight half-edges Q^i p and Q^i (cross p), i < 4 (the
route of the proof of `allLeft_component_finite`, FiniteSupport.lean:79). Geometrically: an even cell carries neSw
(arcs about its NE and SW corners), an odd cell nwSe (NW and SE corners); every component is the four-arc loop
around one lattice vertex (a + 1/2, b + 1/2) with a + b even, through the 2 x 2 block {a, a+1} x {b, b+1}; each of
its four cells carries two of its half-edges (the two ends of one arc); one orbit consists of the four exit
half-edges, the other (of `cross p`) of the four entry half-edges. Scratch E2: period 4 at all 48 ring half-edges
and their cross partners; E3: the two orbits are disjoint at all 48.

## (c) V3 and its corner cells

Derivation (not from the symbol support): `visitedIter_succ'` (Returns.lean:117) at k = 2 gives
V3 = lapVisited (lapIter 2 blank) (visitedIter 2 blank emptyVisited), i.e. (Lap.lean:88)
V3 x = visitedIter 2 blank emptyVisited x || decide (0 < visitCount (lapIter 2 blank) x).
`visitedIter_two_blank` (BlankEarlyStages.lean:208): the first disjunct is true iff x in blankCore.
`lapIter_two_blank` and `visitCount_blankStage2` (BlankEarlyStages.lean:124): visitCount = 2 on the core, 1 on the
ring, 0 elsewhere. Hence V3 x = true iff x in blankCore or x in blankRing: the sixteen cells of [-2, 1] x [-2, 1]
(E14). The nonzero-symbol support of sigma3 is the ring only (the core carries 0): it is NOT V3.

Corner cells of V3 (`IsCornerCell V3 c`: c in V3 and two neighbours on ADJACENT sides outside V3): a cell of the
block has its north neighbour outside iff y = 1, south iff y = -2, east iff x = 1, west iff x = -2; two adjacent
absent sides iff it is one of the four block corners:
(1, 1) north + east; (-2, 1) west + north; (-2, -2) south + west; (1, -2) east + south (E13, E15). No other cell of
V3 is a corner cell (edge cells have one absent neighbour, the core none); cells outside V3 are never corner cells
(the membership clause fails).

## (d) The component of every half-edge of every ring cell

Twelve components, numbered 0-11 in the order found (ring order of blankRing, sides N, E, S, W; E4, E5, E16).
Each listed with its eight half-edges (orbit of the representative, then orbit of its cross partner) and its cells.

- C0 rep <(1,0),N>: (1,0)N (0,0)E (0,1)S (1,1)W | (1,1)S (0,1)E (0,0)N (1,0)W; cells (1,0) (0,0) (0,1) (1,1);
  vertex (1/2, 1/2).
- C1 rep <(1,0),E>: (1,0)E (1,-1)N (2,-1)W (2,0)S | (2,0)W (2,-1)N (1,-1)E (1,0)S; cells (1,0) (1,-1) (2,-1) (2,0);
  vertex (3/2, -1/2).
- C2 rep <(1,1),N>: (1,1)N (2,1)W (2,2)S (1,2)E | (1,2)S (2,2)W (2,1)N (1,1)E; cells (1,1) (2,1) (2,2) (1,2);
  vertex (3/2, 3/2).
- C3 rep <(0,1),N>: (0,1)N (-1,1)E (-1,2)S (0,2)W | (0,2)S (-1,2)E (-1,1)N (0,1)W; cells (0,1) (-1,1) (-1,2) (0,2);
  vertex (-1/2, 3/2).
- C4 rep <(-1,1),S>: (-1,1)S (-2,1)E (-2,0)N (-1,0)W | (-1,0)N (-2,0)E (-2,1)S (-1,1)W; cells (-1,1) (-2,1) (-2,0)
  (-1,0); vertex (-3/2, 1/2).
- C5 rep <(-2,1),N>: (-2,1)N (-3,1)E (-3,2)S (-2,2)W | (-2,2)S (-3,2)E (-3,1)N (-2,1)W; cells (-2,1) (-3,1) (-3,2)
  (-2,2); vertex (-5/2, 3/2).
- C6 rep <(-2,0),S>: (-2,0)S (-3,0)E (-3,-1)N (-2,-1)W | (-2,-1)N (-3,-1)E (-3,0)S (-2,0)W; cells (-2,0) (-3,0)
  (-3,-1) (-2,-1); vertex (-5/2, -1/2).
- C7 rep <(-2,-1),E>: (-2,-1)E (-2,-2)N (-1,-2)W (-1,-1)S | (-1,-1)W (-1,-2)N (-2,-2)E (-2,-1)S; cells (-2,-1)
  (-2,-2) (-1,-2) (-1,-1); vertex (-3/2, -3/2).
- C8 rep <(-2,-2),S>: (-2,-2)S (-3,-2)E (-3,-3)N (-2,-3)W | (-2,-3)N (-3,-3)E (-3,-2)S (-2,-2)W; cells (-2,-2)
  (-3,-2) (-3,-3) (-2,-3); vertex (-5/2, -5/2).
- C9 rep <(-1,-2),E>: (-1,-2)E (-1,-3)N (0,-3)W (0,-2)S | (0,-2)W (0,-3)N (-1,-3)E (-1,-2)S; cells (-1,-2) (-1,-3)
  (0,-3) (0,-2); vertex (-1/2, -5/2).
- C10 rep <(0,-2),N>: (0,-2)N (1,-2)W (1,-1)S (0,-1)E | (0,-1)S (1,-1)W (1,-2)N (0,-2)E; cells (0,-2) (1,-2) (1,-1)
  (0,-1); vertex (1/2, -3/2).
- C11 rep <(1,-2),E>: (1,-2)E (1,-3)N (2,-3)W (2,-2)S | (2,-2)W (2,-3)N (1,-3)E (1,-2)S; cells (1,-2) (1,-3) (2,-3)
  (2,-2); vertex (3/2, -5/2).

The 48 ring half-edges, by component (E16): (1,0): N C0, E C1, S C1, W C0; (1,1): N C2, E C2, S C0, W C0;
(0,1): N C3, E C0, S C0, W C3; (-1,1): N C3, E C3, S C4, W C4; (-2,1): N C5, E C4, S C4, W C5;
(-2,0): N C4, E C4, S C6, W C6; (-2,-1): N C6, E C7, S C7, W C6; (-2,-2): N C7, E C7, S C8, W C8;
(-1,-2): N C7, E C9, S C9, W C7; (0,-2): N C10, E C10, S C9, W C9; (1,-2): N C10, E C11, S C11, W C10;
(1,-1): N C1, E C1, S C10, W C10. Both arcs of every ring cell are covered (two components per ring cell).
The components contain core cells (C0, C4, C7, C10) and cells outside the previously visited region (all others):
they are NOT restricted to the ring.

## (e) Distinct components

Twelve, pairwise distinct: the eight-element lists are pairwise disjoint, so the representative of each is not in
the complete list of any other; since each list is the COMPLETE component, the representatives are pairwise not
curve-connected. Proof route: completeness of each list (two orbits + period 4 + `connected_iff_two_orbits` +
`orbit_iff_period_representatives`), then a closed `decide` that rep_j is not in list_i (i != j). Deduplication
of the 48 half-edges: each lies in the complete list of exactly one representative, hence is connected to it.

## (f) Relation to the origin component; mirror images

Origin component (E11): (0,0)S (-1,0)E (-1,-1)N (0,-1)W | (0,-1)N (-1,-1)E (-1,0)S (0,0)W, cells = blankCore, the
loop around (-1/2, -1/2). None of C0-C11 contains axisEdge (E12): none is the origin component. C0, C4, C7, C10
each SHARE A CELL with the origin component through the other arc: (0,0), (-1,0), (-1,-1), (0,-1) respectively; the
other eight share no cell with it.

Mirror images under reflectHalfEdge (Reflection.lean:55), with T3 reflection-invariant (blank_reflInvariant,
lapIter_reflect / stage_reflect, connected_reflect): C0 <-> C10, C2 <-> C11, C3 <-> C9, C4 <-> C7, C5 <-> C8 (each the
image of the other's representative's component; E10); C1 and C6 are their own mirror images (the reflected
list equals the list: E10 third field true); they are exactly the two that meet the mirror line, the loops around
the vertices (3/2, -1/2) and (-5/2, -1/2).

## (g) Stage-3 checks (holds = H, fails = F with an offending cell or half-edge)

| C | all-odd (d) | visited (a1) | off Gamma_3 (a2) | not MeetsLine (b) | AboveLine (c) | corner-free (e) |
|---|---|---|---|---|---|---|
| 0 | F (0,0) symbol 0 | H | F (0,0) in core | H | H | F (1,1) N+E |
| 1 | F (2,-1),(2,0) | F (2,-1),(2,0) | H | F e.g. <(1,0),S> | F e.g. <(1,-1),N> | H |
| 2 | F (2,1),(2,2),(1,2) | F same | H | H | H | F (1,1) N+E |
| 3 | F (-1,2),(0,2) | F same | H | H | H | H |
| 4 | F (-1,0) | H | F (-1,0) | H | H | F (-2,1) W+N |
| 5 | F (-3,1),(-3,2),(-2,2) | F same | H | H | H | F (-2,1) W+N |
| 6 | F (-3,0),(-3,-1) | F same | H | F e.g. <(-2,0),S> | F e.g. <(-3,-1),N> | H |
| 7 | F (-1,-1) | H | F (-1,-1) | H | F all (rows -1, -2) | F (-2,-2) S+W |
| 8 | F (-3,-2),(-3,-3),(-2,-3) | F same | H | H | F all | F (-2,-2) S+W |
| 9 | F (-1,-3),(0,-3) | F same | H | H | F all | H |
| 10 | F (0,-1) | H | F (0,-1) | H | F all | F (1,-2) E+S |
| 11 | F (1,-3),(2,-3),(2,-2) | F same | H | H | F all | F (1,-2) E+S |

(E7, E8, E9, E12, E15.) The even cells of each component are exactly its cells outside the ring (sigma3 = 1 on the
ring, 0 elsewhere). The unvisited cells are its cells outside [-2, 1]^2. On-line half-edges of C1: (1,-1)N, (2,0)S,
(2,-1)N, (1,0)S; of C6: (-2,0)S, (-3,-1)N, (-2,-1)N, (-3,0)S.

## (h) Survivors

NONE. Every component fails (d) all-oddness; every component also fails a STAGE-3 conjunct of StageAnchorFree
(C1, C2, C3, C5, C6, C8, C9, C11 fail visitedness; C0, C4, C7, C10 fail current-curve exclusion). No component
passes even the five non-parity stage-3 checks together. No lookahead clause is needed: conjuncts 3 and 4 of
StageAnchorFree are "not checked — not needed for exclusion".

## (i) Expected verdict

B (no occurrence at stage 3). Coverage: if Target(p), then (d) at w = p.cell (p is connected to itself) gives
parity (sigma3 p.cell) = 1, and (a2) at w = p.cell gives not GammaCell sigma3 p.cell; by `stage3_witness_iff`
(Stage3Witness.lean:84) p.cell is in blankRing, so p is one of the 48 ring half-edges and K(p) is one of C0-C11,
each of which fails (d). (Equally, (d) alone forces p.cell into the ring, since parity (sigma3 x) = 1 iff x is in
blankRing.) Excluding conditions: all-oddness (d) excludes every candidate; independently, the stage-3 part of (a)
(visitedness or current-curve exclusion) excludes every candidate. The strongest simple conclusion: for every
half-edge p, K(p) has a cell of parity 0 — not even all-oddness holds for any stage-3 component meeting a ring cell
(indeed for any half-edge p).

## (j) Scratch evaluations (file A/own_eval.lean; R1 failed (F1), R2 output A/own_eval.out)

All `#eval`, scratch only, on: `tiling blankStage3` (the frozen stage-3 tiling; NO symbol update), `allLeft`,
`blankStage3`, `blankCore`, `blankRing`, `cross`, `midpoint`, `reflectHalfEdge`, `neighbour`, my own explicit V3
formula `ownV3 x = decide (x in blankCore or x in blankRing)` (derived by hand in (c)), and helper lists:
- E1: T3 c = allLeft c for all c in [-6, 5]^2 -> true.
- E2: power 4 p = p and power 4 (cross p) = cross p in T3's curve graph, for the 48 ring half-edges -> true.
- E3: orbit(p) and orbit(cross p) (four powers each) disjoint, for the 48 -> true.
- E4: number of components after deduplication by list membership -> 12.
- E5: each representative with its eight half-edges (the two orbits).
- E6: cells of each component. E7: blankStage3 symbol of each cell.
- E8: per component: all cells odd?, all in ownV3?, some cell in blankCore?, some half-edge with (midpoint q).2 =
  -1?, all half-edges with 0 <= cell.2?, cells passing ownCorner ownV3.
- E9: per component, the offending cells/half-edges for each check.
- E10: per component, the index of the component holding reflectHalfEdge(rep), and whether the reflected list
  is contained in the own list.
- E11: the origin component's eight half-edges (two orbits of axisEdge in T3) and its cells.
- E12: per component, whether it contains axisEdge and which of its cells are cells of the origin component.
- E13/E14/E15: cells of [-6, 5]^2 passing ownCorner ownV3 / in ownV3 / their absent adjacent side pairs.
- E16: the component index of each of the 48 ring half-edges.
No `lapIter`, `visitedIter`, `visitCount`, `lapSymbols` or term of the walker was evaluated (the first four are
noncomputable; V3 enters only through my hand-derived explicit formula). No field of a stage beyond 3 was formed.
