# Blind derivation and classification at stage 5 of the blank history (milestone m6-stage5-residual-components)

Written by the Claude Opus 5.5 subagent in Phase 0, BEFORE the sealed directory was listed, named in a command or
opened. Working note, not the report. Sources: the repository's definitions and the kernel-checked stage-0-3 results at
the baseline 113b9ac7a9615741b91ff11ad52f9f0f9e7f9213 (BlankEarlyStages.lean, Stage3Witness.lean,
Stage3Components.lean, Stage3ResidualTarget.lean), by hand, and the bounded scratch evaluation A/own_eval.lean (round
R1 10:33:56-10:34:00, exit 0, output A/own_eval.out, 17 #eval E1-E17). Notation: sigma_k := lapIter k blank,
V_k := visitedIter k blank emptyVisited, T_k := tiling sigma_k, K(p) := the half-edges q with T5.CurveConnected p q,
Gamma_k := the curve component of axisEdge = <(0,0), south> in T_k. Cells (x, y); neighbour north = (x, y + 1),
east = (x + 1, y). core := blankCore = (0,0), (-1,0), (-1,-1), (0,-1); ring := blankRing = (1,0), (1,1), (0,1),
(-1,1), (-2,1), (-2,0), (-2,-1), (-2,-2), (-1,-2), (0,-2), (1,-2), (1,-1); block := core and ring = [-2, 1] x [-2, 1].

What I knew before this note (disclosure): the brief's rules, its section 3 list of reviewed results, its section 4.1
outline (a)-(j), the commission (its verdict options A/B/C and its section 5 examples "if all odd cells lie on
Gamma_5, or every component contains an even cell"), the record's header (the orchestrating session's recall of the
proved stage-3 facts), the previous report and the previous blind classification (stage 3 only), and the docstrings
of the reviewed modules (stages 0-3). The brief does not name the new modules, the fixed statements, the expected
verdict or any stage-4/5 fact. Nothing below comes from the sealed directory (not listed, not named, not opened). No
fact below is inferred by analogy with an earlier stage: each stage-4/5 fact is derived from the definitions and the
reviewed identities and checked by a bounded evaluation on the explicit fields (where a stage-4/5 object coincides
with an earlier one, the coincidence is itself an evaluated or cell-by-cell equality, stated as such).

## (a) The exact target

`BlankResidualOccurrence 5 p` (Stage3ResidualTarget.lean:41) is
`5 % 2 = 1 /\ AllOddCornerFreeResidual sigma_5 V_5 p`; the first conjunct holds. `AllOddCornerFreeResidual sigma_5
V_5 p` (Stage3ResidualTarget.lean:33) is the conjunction of the five clauses:
- (a) `StageAnchorFree sigma_5 V_5 p` (ComponentToggle.lean:346): `forall (w : Cell) (s : Side),
  T5.CurveConnected p <w, s> -> V_5 w = true /\ not GammaCell sigma_5 w /\ not GammaCell (lapSymbols sigma_5) w /\
  not CompanionCell (lapSymbols sigma_5) w`. For every cell w carrying a half-edge of K(p):
  1. `V_5 w = true`: visited at stage 5 — a STAGE-5 statement;
  2. `not GammaCell sigma_5 w`: no side of w on Gamma_5, i.e. off Gamma_5 through EITHER arc (`GammaCell`,
     Companions.lean:38) — a STAGE-5 statement;
  3. `not GammaCell (lapSymbols sigma_5) w`: off Gamma_6, the origin curve of the field after lap 5 — refers to
     STAGE 6 (lookahead);
  4. `not CompanionCell (lapSymbols sigma_5) w` (Companions.lean:41): off the companions attached by lap 6 (the
     lap of the stage-6 field; components of the stage-6 tiling) — refers to STAGE 6 (lookahead).
- (b) `not MeetsLine T5 p` (AxisIncidence.lean:48): no q in K(p) is `OnMirrorLine` ((midpoint q).2 = -1,
  AxisEdges.lean:56).
- (c) `forall q, T5.CurveConnected p q -> AboveLine q` (AxisEdges.lean:219: 0 <= q.cell.2).
- (d) `forall w s, T5.CurveConnected p <w, s> -> parity (sigma_5 w) = 1`.
- (e) `forall w s, T5.CurveConnected p <w, s> -> not IsCornerCell V_5 w` (CornerCells.lean:28).
Stage-5 statements: the parity of the index, (a)1, (a)2, (b), (c), (d), (e). Referring to stage 6: (a)3 and (a)4
only. p's own cell is always a cell of K(p): `T5.CurveConnected p <p.cell, p.side>` is `.refl p` (structure eta).

## (b) Lap 3 and the stage-4 field at every cell

sigma_3 = `blankStage3` (`lapIter_three_blank`, BlankEarlyStages.lean:204): 1 on the ring, 0 at every other cell
(BlankEarlyStages.lean:50). Its complete lap (reviewed): `exists_lap_blankStage3` (BlankEarlyStages.lean:94), length
4; `itinerary_blankStage3_trace` (BlankEarlyStages.lean:77): indices 0-4 are `blankCoreTrace ++ [axisEdge]` =
(0,0)S, (-1,0)E, (-1,-1)N, (0,-1)W, then axisEdge. Visit count of EVERY cell in lap 3 (`visitCount_blankStage3`,
BlankEarlyStages.lean:141): 1 on the core, 0 elsewhere.

Stage 4: `lapIter_succ' 3 blank` (Returns.lean:112) gives sigma_4 = `lapSymbols blankStage3`, and
`lapSymbols sigma x = sigma x + increment (visitCount sigma x)` (Lap.lean:84). The core and the ring are disjoint
(the reviewed closed fact used in `lapSymbols_blankStage2`). Closed `Fin 4` arithmetic, cell by cell:
- x in the core: (0 : Fin 4) + increment 1 = 1;
- x in the ring: (1 : Fin 4) + increment 0 = 1;
- every other cell: (0 : Fin 4) + increment 0 = 0.
So sigma_4 x = (if x in core or x in ring then 1 else 0): the value 1 on the sixteen cells of the block, the value 0
at every cell outside the block. Scratch E3: the counting-rule stand-in applied to `blankStage3` (L = 4) equals this
field on the box [-8, 7]^2; outside the box both vanish (the period's cells are core cells; sigma_3 vanishes off the
ring).

## (c) Stage 4: tiling, complete lap 4, visit counts; the stage-5 field at every cell

Tiling: sigma_4 takes only the values 0 and 1, both of rotor `left` (`rotorOf`, Symbols.lean:34), so T4 = `allLeft`
(FiniteSupport.lean:41) at every cell (case split on block membership; E4 agrees on the box). Frozen itinerary
(`itinerary`, Itinerary.lean:30) of sigma_4: bounded first-return search over the indices 1..1000 returns 4 (E5); on
the reviewed `itinerary`: 0 < 4, closure `itinerary sigma_4 4 = axisEdge`, no return at 1, 2, 3 (E6); indices 0-4 =
`blankCoreTrace ++ [axisEdge]` (E6). So lap 4, the complete first directed period (closure, first return =
minimality), has length 4 (`exists_lap_of_first_return`, LapTrace.lean:37). Cell list of one period:
[(0,0), (-1,0), (-1,-1), (0,-1)]. Visit count of EVERY cell in lap 4 (`visitCount_eq_count_of_first_return`,
LapTrace.lean:42): 1 on the core, 0 elsewhere (E7).

Stage 5: `lapIter_succ' 4 blank` gives sigma_5 = `lapSymbols sigma_4`:
- x in the core: (1 : Fin 4) + increment 1 = 2;
- x in the ring: (1 : Fin 4) + increment 0 = 1;
- every other cell: (0 : Fin 4) + increment 0 = 0.
So sigma_5 x = (if x in core then 2 else if x in ring then 1 else 0): 2 on the four core cells, 1 on the twelve ring
cells, 0 at every cell outside the block. Scratch E8: the stand-in applied to sigma_4 (L = 4) equals this field on the
box; outside the box both vanish.

## (d) The visited sets V_4 and V_5

V_3 x = true iff x in core or x in ring (`visitedIter_three_blank`, Stage3Components.lean:101).
V_4 = `lapVisited (lapIter 3 blank) V_3` (`visitedIter_succ' 3`, Returns.lean:117), and `lapVisited sigma V x =
V x || decide (0 < visitCount sigma x)` (Lap.lean:88); with the lap-3 visit counts (1 on the core, 0 elsewhere):
V_4 x = (core or ring) || core = (core or ring).
V_5 = `lapVisited (lapIter 4 blank) V_4` (`visitedIter_succ' 4`); with the lap-4 visit counts (1 on the core, 0
elsewhere): V_5 x = (core or ring) || core = (core or ring).
So V_4 = V_5 = the sixteen cells of the block, exactly (E9: 16 cells each on the box, equal to V_3 there; outside the
box V_3 is false and both counts vanish). Derived through the reviewed updates, not from the symbol support (which is
the ring alone at stage 3 and happens to be the block at stages 4 and 5).

## (e) Stage 5, FROZEN: tiling, the complete first directed period of Gamma_5, visit counts, cells of Gamma_5

Tiling: rotorOf 2 = `right` on the core, rotorOf 1 = rotorOf 0 = `left` at every other cell; this is cell by cell the
rotor field of `blankStage2` (2 on the core, 0 elsewhere), so T5 = `tiling blankStage2` at every cell (E10 agrees on
the box). No symbol update is formed: the stage-5 traversal below is frozen geometry.

Frozen itinerary of sigma_5: bounded first-return search over the indices 1..1000 returns 20 (E11); on the reviewed
`itinerary`: 0 < 20, closure `itinerary sigma_5 20 = axisEdge`, no return at 1..19 (E12); the indices 0-20 equal
`blankStage2Trace ++ [axisEdge]` (E12, an evaluated equality). The twenty entry half-edges of one period:
0 (0,0)S, 1 (1,0)W, 2 (1,1)S, 3 (0,1)E, 4 (0,0)N, 5 (-1,0)E, 6 (-1,1)S, 7 (-2,1)E, 8 (-2,0)N, 9 (-1,0)W,
10 (-1,-1)N, 11 (-2,-1)E, 12 (-2,-2)N, 13 (-1,-2)W, 14 (-1,-1)S, 15 (0,-1)W, 16 (0,-2)N, 17 (1,-2)W, 18 (1,-1)S,
19 (0,-1)E; index 20 is (0,0)S = axisEdge. So the complete first directed period of Gamma_5 has length 20.

Visit count of EVERY cell in this frozen traversal (`visitCount_eq_count_of_first_return`, cell list of the period):
2 on each core cell (indices 0/4, 5/9, 10/14, 15/19), 1 on each ring cell, 0 at every other cell (E13: 16 cells with a
positive count, all in the block).

Cells of Gamma_5 through either arc (`gammaCell_iff`, Companions.lean:43: GammaCell sigma x iff 0 < visitCount sigma
x): exactly the sixteen cells of the block. Core cells: both arcs on Gamma_5 (count 2). Ring cells: exactly one arc on
Gamma_5 (count 1), namely the arc of the listed entry side (E16; entry side + its tile mate): (1,0) {W,N}; (1,1)
{S,W}; (0,1) {E,S}; (-1,1) {S,W}; (-2,1) {E,S}; (-2,0) {N,E}; (-2,-1) {E,S}; (-2,-2) {N,E}; (-1,-2) {W,N}; (0,-2)
{N,E}; (1,-2) {W,N}; (1,-1) {S,W}. The other arc of a ring cell is off Gamma_5 and lies on some other component of
T5, but the CELL is a cell of Gamma_5: `GammaCell` is cellwise. Consistency check (not needed): the other Q-orbit of
the origin component, of `cross axisEdge` = <(0,-1), north> (the exit half-edges), closes at Q^20 and passes the same
sixteen cells; none of its half-edges is an entry of the listed period (E15).

## (f) The stage-5 odd cells

parity (sigma_5 x) = 1 iff sigma_5 x is 1 or 3 iff x is a ring cell (core: parity 2 = 0; outside the block:
parity 0 = 0). The exact finite list: the twelve ring cells (1,0), (1,1), (0,1), (-1,1), (-2,1), (-2,0), (-2,-1),
(-2,-2), (-1,-2), (0,-2), (1,-2), (1,-1) (E14 on the box; outside the box sigma_5 = 0). EVERY one of them is a cell of
Gamma_5 (visit count 1 in the frozen stage-5 traversal; E14, E17). No stage-5 odd cell lies off Gamma_5.

## (g) The commission's section 5: a simple complete exclusion

YES: all stage-5 odd cells lie on Gamma_5: forall w, parity (sigma_5 w) = 1 -> GammaCell sigma_5 w.
Exclusion, for EVERY half-edge p: if `AllOddCornerFreeResidual sigma_5 V_5 p`, then clause (d) at w = p.cell,
s = p.side (p is curve-connected to itself) gives parity (sigma_5 p.cell) = 1, hence GammaCell sigma_5 p.cell; and
the SECOND conjunct of clause (a) at the same cell gives not GammaCell sigma_5 p.cell; contradiction. Hence
not BlankResidualOccurrence 5 p for every p.
What it uses: the proved equality of lapIter 5 blank with the explicit field (two `lapSymbols` transitions through
`lapIter_succ'`, from `lapIter_three_blank` and `visitCount_blankStage3` and from the complete lap 4 of sigma_4); the
complete frozen stage-5 period (closure at 20, first return) and its cell list, giving the visit count of every cell
(`visitCount_eq_count_of_first_return`); `gammaCell_iff`; clause (d) and conjunct (a)2 at p's own cell only.
Why it covers EVERY half-edge: p's own cell is a cell of K(p) for every p (reflexivity), so no candidate population,
no component enumeration and no bound on where a component extends is needed; a component through the off-Gamma_5
arc of a ring cell still contains that ring cell, which is a cell of Gamma_5 (cellwise exclusion, not component
inequality).
A second, independent complete exclusion (noted, not needed): V_5 equals the set of cells of Gamma_5 (both are the
block), so conjuncts (a)1 and (a)2 at p's own cell are already incompatible for every p (no parity used).
The geometric investigation stops here: no component of T5 is classified; clauses (b), (c), (e) are not evaluated
(not needed); the lookahead conjuncts (a)3 and (a)4 are not checked—not needed for exclusion.

## (h) Survivors

NONE. There is no candidate at all: the set of half-edges whose own cell is odd and off Gamma_5 is empty. No clause
remains; stage 6 is not needed and nothing about it was constructed, evaluated or reasoned about.

## (i) Expected verdict

B (no occurrence at stage 5): forall p, not BlankResidualOccurrence 5 p. Carried by: clause (d) (all-oddness) together
with the second conjunct of `StageAnchorFree` (off Gamma_5), both at p's own cell, because every stage-5 odd cell is a
cell of Gamma_5. Independently: the first two conjuncts of `StageAnchorFree` (visited; off Gamma_5) at p's own cell,
because V_5 is exactly the set of Gamma_5 cells. Not used: (b), (c), (e), (a)3, (a)4. A possible symbolic combination
with the reviewed `no_blankResidualOccurrence_one` (Stage3ResidualTarget.lean:119) and
`no_blankResidualOccurrence_three` (Stage3ResidualTarget.lean:112): an occurrence at an odd return r has r >= 7 (r odd
and r not 1, 3, 5); this concerns the returns 1, 3, 5 only and excludes nothing at any later return.

## (j) Scratch evaluations (A/own_eval.lean; one round, R1, exit 0; output A/own_eval.out, 134 lines, 0 diagnostics)

Every #eval evaluates only: `itinerary` and the map Q of `tiling` at the explicit fields `blankStage3`, own4 (= the
stage-4 field of (b)) and own5 (= the stage-5 field of (c)); my stand-in `ownLapByCount` (one lap by the counting
rule: sigma x + increment (occurrences of x in the cell list of one period)) applied to `blankStage3` and own4 ONLY,
never to own5; my explicit visited-set formulas; explicit lists; `tiling`, `allLeft`, `blankStage2`, `parity`,
`cross`, `Tile.mate` on explicit cells. Bounds: first-return searches over the indices 1..1000; listings of one
period (5 or 21 indices; Q-orbits of 20 or 21 entries); field and set comparisons on the box [-8, 7]^2 (256 cells).
- E1: first return of `blankStage3` in 1..1000 -> some 4 (sanity; reviewed length 4).
- E2: on the reviewed itinerary of `blankStage3`, L = 4: (0 < 4, closure, no earlier return) = (true, true, true);
  its cell list = the core in trace order; counts on the box: 1 at the four core cells, 0 elsewhere.
- E3: stand-in applied to `blankStage3` with L = 4 equals own4 on the box -> true; own4's nonzero cells there: the 16
  block cells, value 1.
- E4: `tiling own4 c = allLeft c` on the box -> true.
- E5: first return of own4 in 1..1000 -> some 4.
- E6: on the reviewed itinerary of own4, L = 4: (true, true, true); indices 0-4 listed; equal to
  `blankCoreTrace ++ [axisEdge]` -> true.
- E7: counts of the frozen stage-4 period on the box: 1 at the four core cells, nothing else.
- E8: stand-in applied to own4 with L = 4 equals own5 on the box -> true; own5's nonzero cells: core 2, ring 1.
- E9: my V_4 and V_5 (V_3 || lap-3 counts; then || lap-4 counts) on the box: 16 and 16 cells, both equal to V_3 on the
  box -> (16, 16, true, true, the block's 16 cells).
- E10: `tiling own5 c = tiling blankStage2 c` on the box -> true.
- E11: first return of own5 in 1..1000 -> some 20.
- E12: on the reviewed itinerary of own5, L = 20: (true, true, true); indices 0-20 listed; equal to
  `blankStage2Trace ++ [axisEdge]` -> true.
- E13: counts of the frozen stage-5 period on the box: 2 at the core cells, 1 at the ring cells; 16 cells.
- E14: odd cells of own5 on the box: exactly the 12 ring cells, each with count 1.
- E15: the Q-orbit of `cross axisEdge` in `tiling own5` (21 entries): Q^20 returns to it -> true; 16 distinct cells,
  all with a positive count; disjoint from the entry period -> true.
- E16: per ring cell, its entry half-edge(s) in the stage-5 period with the tile mate: one each, listed in (e).
- E17: every cell of my V_5 and every odd cell of own5 on the box has a positive count -> (true, true).
Not evaluated: `lapIter`, `visitedIter`, `visitCount`, `lapSymbols` (noncomputable), any term of the walker, any
symbol update of the stage-5 field, anything about stage 6. Failures or reruns in Phase 0: none.
