# Blind derivation and classification at stage 9 of the blank history (milestone m6-stage9-residual-components)

Written by the Claude Opus 5.5 subagent in Phase 0, BEFORE the sealed directory was listed, named in a command or
opened. Working note, not the report. Sources: the repository's definitions and the kernel-checked stage-0-7 results at
the baseline 3faac026e20862a7eb5b15ef8b9a8aa6242296f4 (BlankEarlyStages.lean, Stage3Components.lean,
Stage3ResidualTarget.lean, BlankStage45.lean, Stage5ResidualTarget.lean, BlankStage67.lean, Stage7ResidualTarget.lean),
by hand, and the bounded scratch evaluation A/own_eval.lean (round R1 19:25:47-19:25:51 GMT, exit 0, output
A/own_eval.out, 106 lines, 17 #eval E1-E17).
Notation: sigma_k := lapIter k blank, V_k := visitedIter k blank emptyVisited, T_k := tiling sigma_k, K(p) := the
half-edges q with T9.CurveConnected p q, Gamma_k := the curve component of axisEdge = <(0,0), south> in T_k. Cells (x, y);
neighbour north = (x, y + 1), east = (x + 1, y), south = (x, y - 1), west = (x - 1, y). core := blankCore = (0,0),
(-1,0), (-1,-1), (0,-1); ring := blankRing = (1,0), (1,1), (0,1), (-1,1), (-2,1), (-2,0), (-2,-1), (-2,-2), (-1,-2),
(0,-2), (1,-2), (1,-1); block := core and ring = [-2, 1] x [-2, 1] (sixteen cells; core and ring are disjoint, the
reviewed closed fact used in `lapSymbols_blankStage3`). loop8 := my list ownLoop = (0,0), (1,0), (1,-1), (0,-1): the four
cells around the lattice vertex (1/2, -1/2), the south-east corner of the origin cell (two core cells, (0,0) and (0,-1),
and two ring cells, (1,0) and (1,-1)). oddColour (x, y) is (x + y) % 2 = 1 (Int emod: (-1) % 2 = 1).

What I knew before this note (disclosure): the brief's rules, its section 3 list of reviewed results (stages 0-7) and its
section 4.1 outline (a)-(j); the commission (its verdict options A/B/C, its section 5 instruction "First test whether
every odd cell lies on Γ₉, or whether another simple complete obstruction suffices."); the record's header (the
orchestrating session's disclosure: it recalled the stage-7 field as the committed module states it, 1 on the core, 2 on
the ring, 0 elsewhere, began the phrase "lap 7 from this: rotors" and stopped; it determined nothing about stage 8 or
later); the previous milestone's report and blind classification (stage 7); the docstrings and statements of the
reviewed modules (stages 0-7); the context displayed to me by the harness at launch (project notes and a memory index of
the orchestrating session), which mentions the reviewed stage-7 verdict and that stage 8 was not constructed, and holds no
stage-8 or stage-9 fact. The brief does not name the new modules, the fixed statements, the expected verdict or any
stage-8/9 fact. Nothing below comes from the sealed directory (not listed, not named, not opened). No stage-8/9 fact below
is inferred by analogy with an earlier stage: each is derived from the definitions and the reviewed identities and
checked by a bounded evaluation on my explicit fields; where a stage-9 object coincides with a stage-8 one (the tiling,
hence the frozen period), the coincidence is derived cellwise (rotorOf 3 = rotorOf 2 = right) and evaluated, stated as
such; where a stage-8 object differs from the stage-7 one (the period), the difference is evaluated too (E6). Nothing
about stage 10 is formed: no lap is applied to the stage-9 field, and neither lookahead conjunct is evaluated.

## (a) The exact target

`BlankResidualOccurrence 9 p` (Stage3ResidualTarget.lean:41) is `9 % 2 = 1 /\ AllOddCornerFreeResidual sigma_9 V_9 p`;
the first conjunct holds. `AllOddCornerFreeResidual sigma_9 V_9 p` (Stage3ResidualTarget.lean:33) is the conjunction:
- (a) `StageAnchorFree sigma_9 V_9 p` (ComponentToggle.lean:346): `forall (w : Cell) (s : Side), T9.CurveConnected p
  <w, s> -> V_9 w = true /\ not GammaCell sigma_9 w /\ not GammaCell (lapSymbols sigma_9) w /\
  not CompanionCell (lapSymbols sigma_9) w`. For every cell w carrying a half-edge of K(p):
  1. `V_9 w = true`: visited at stage 9 — a STAGE-9 statement;
  2. `not GammaCell sigma_9 w`: no side of w on Gamma_9, i.e. off Gamma_9 through EITHER arc (`GammaCell`,
     Companions.lean:38) — a STAGE-9 statement;
  3. `not GammaCell (lapSymbols sigma_9) w`: off the origin curve of the field after lap 9 (Gamma_10) — refers to
     STAGE 10 (lookahead);
  4. `not CompanionCell (lapSymbols sigma_9) w` (Companions.lean:41): off the companions attached by lap 10 (the lap of
     the stage-10 field; components of the stage-10 tiling) — refers to STAGE 10 (lookahead).
- (b) `not MeetsLine T9 p` (AxisIncidence.lean:48): no q in K(p) is `OnMirrorLine` ((midpoint q).2 = -1,
  AxisEdges.lean:56: the south side of a row-0 cell or the north side of a row-(-1) cell).
- (c) `forall q, T9.CurveConnected p q -> AboveLine q` (AxisEdges.lean:219: 0 <= q.cell.2).
- (d) `forall w s, T9.CurveConnected p <w, s> -> parity (sigma_9 w) = 1`.
- (e) `forall w s, T9.CurveConnected p <w, s> -> not IsCornerCell V_9 w` (CornerCells.lean:28: w in V_9 and the
  neighbours of w on two adjacent sides absent from V_9).
Stage-9 statements: the parity of the index, (a)1, (a)2, (b), (c), (d), (e). Referring to stage 10: (a)3 and (a)4 only.
p's own cell is always a cell of K(p): `T9.CurveConnected p <p.cell, p.side>` is `.refl p` (structure eta).

## (b) Lap 7 and the stage-8 field at every cell

sigma_7 = `blankStage7` (`lapIter_seven_blank`, BlankStage67.lean:103): 1 on the core, 2 on the ring, 0 at every other
cell (BlankStage67.lean:39). Its complete frozen traversal (reviewed): `exists_lap_blankStage7` (BlankStage67.lean:111),
length 4; `itinerary_blankStage7_trace` (BlankStage67.lean:108): indices 0-4 are `blankCoreTrace ++ [axisEdge]`. Visit
count of EVERY cell in lap 7, the lap of sigma_7 (`visitCount_blankStage7`, BlankStage67.lean:115): 1 on the core, 0
elsewhere.

Stage 8: `lapIter_succ' 7 blank` (Returns.lean:112) gives sigma_8 = `lapSymbols sigma_7` = `lapSymbols blankStage7`, and
`lapSymbols sigma x = sigma x + increment (visitCount sigma x)` (Lap.lean:84). Closed `Fin 4` arithmetic, cell by cell:
- x in the core: (1 : Fin 4) + increment 1 = 2;
- x in the ring: (2 : Fin 4) + increment 0 = 2;
- every other cell: (0 : Fin 4) + increment 0 = 0.
So sigma_8 x = (if x in core or x in ring then 2 else 0): the value 2 on the sixteen block cells, the value 0 at every
other cell. Scratch E3: the counting-rule stand-in applied to `blankStage7` (L = 4) equals this field on the box
[-8, 7]^2 (its nonzero cells there: the 16 block cells, value 2); outside the box both vanish (sigma_7 vanishes off the
block, and the cells of the stage-7 period are core cells, all in the box: E2).

## (c) Stage 8: tiling, complete lap 8, visit counts; the stage-9 field at every cell

Tiling: `rotorOf` (Symbols.lean:34) is `right` on 2 and `left` on 0, so T8 has rotor `right` exactly on the block and
`left` at every other cell (E4: exactly the 16 block cells on the box; off the box sigma_8 = 0). The tile of a cell is
`Tile.ofRotor (oddColour x)` of its rotor (TruchetTiles.lean:40, 48): on the block an even cell carries nwSe (N-W, S-E)
and an odd cell neSw (N-E, S-W); off the block the reverse. The four cells met: (0,0) even -> nwSe; (1,0) odd -> neSw;
(1,-1) even -> nwSe; (0,-1) odd -> neSw.

Frozen itinerary (`itinerary`, Itinerary.lean:30) of sigma_8, by hand: <(0,0),S> -> exit E -> <(1,0),W> -> exit S ->
<(1,-1),N> -> exit W -> <(0,-1),E> -> exit N -> <(0,0),S> = axisEdge. Bounded first-return search over the indices
1..1000 returns 4 (E5); on the reviewed `itinerary`: 0 < 4, closure `itinerary sigma_8 4 = axisEdge`, no return at 1, 2, 3
(E6); indices 0-4 = ownTrace8 ++ [axisEdge], where ownTrace8 = [<(0,0),S>, <(1,0),W>, <(1,-1),N>, <(0,-1),E>] (E6, an
evaluated equality); the same listing is NOT `blankCoreTrace ++ [axisEdge]` (E6: false) — the stage-8 origin curve is not
the stage-7 core loop. So lap 8, the complete first directed period (closure, first return = minimality), has length 4
(`exists_lap_of_first_return`, LapTrace.lean:37). Cell list of one period: [(0,0), (1,0), (1,-1), (0,-1)] = loop8 (E7).
Visit count of EVERY cell in lap 8 (`visitCount_eq_count_of_first_return`, LapTrace.lean:42): 1 on each of the four
loop8 cells, 0 at every other cell (E7; every cell of the period lies in the box, so the count vanishes off the box too).

Stage 9: `lapIter_succ' 8 blank` gives sigma_9 = `lapSymbols sigma_8`:
- x in loop8 ((0,0), (1,0), (1,-1), (0,-1)): (2 : Fin 4) + increment 1 = 3;
- x in the block but not in loop8 (twelve cells: the core cells (-1,0), (-1,-1) and the ring cells (1,1), (0,1),
  (-1,1), (-2,1), (-2,0), (-2,-1), (-2,-2), (-1,-2), (0,-2), (1,-2)): (2 : Fin 4) + increment 0 = 2;
- every other cell: (0 : Fin 4) + increment 0 = 0.
So sigma_9 x = (if x in loop8 then 3 else if x in core or x in ring then 2 else 0): 3 on the four loop8 cells, 2 on the
other twelve block cells, 0 at every cell outside the block. Scratch E8: the stand-in applied to my sigma_8 (L = 4)
equals this field on the box (its nonzero cells there: loop8 3, the other block cells 2); outside the box both vanish
(the lap-8 period's cells are loop8 cells, in the box).

## (d) The visited sets V_8 and V_9

V_7 x = true iff x in core or x in ring (`visitedIter_seven_blank`, BlankStage67.lean:148).
V_8 = `lapVisited (lapIter 7 blank) V_7` (`visitedIter_succ' 7`, Returns.lean:117), and `lapVisited sigma V x =
V x || decide (0 < visitCount sigma x)` (Lap.lean:88); with the lap-7 visit counts (1 on the core, 0 elsewhere):
V_8 x = (core or ring) || core = (core or ring).
V_9 = `lapVisited (lapIter 8 blank) V_8` (`visitedIter_succ' 8`); with the lap-8 visit counts (1 on loop8, 0
elsewhere) and loop8 inside the block (E9): V_9 x = (core or ring) || loop8 = (core or ring).
So V_8 = V_9 = the sixteen cells of the block, exactly (E9: 16 cells each on the box, both equal to V_7 there; outside
the box V_7 is false and both counts vanish). Derived through the reviewed updates, not from the symbol support (which
happens to be the block at stages 8 and 9 as well; that coincidence is not used).

## (e) Stage 9, FROZEN: tiling, the complete first directed period of Gamma_9, visit counts, cells of Gamma_9

Tiling: rotorOf 3 = rotorOf 2 = `right`, rotorOf 0 = `left`; so sigma_9 has rotor `right` exactly on the block and `left`
at every other cell — cell by cell the rotor field of sigma_8 (a case split on loop8 / block membership); hence T9 = T8 at
every cell (E10 agrees on the box, tiles and rotors; off the box both fields are 0). No symbol update is formed: the
stage-9 traversal below is frozen geometry.

Frozen itinerary of sigma_9: bounded first-return search over the indices 1..1000 returns 4 (E11); on the reviewed
`itinerary`: 0 < 4, closure `itinerary sigma_9 4 = axisEdge`, no return at 1, 2, 3 (E12); indices 0-4 equal
ownTrace8 ++ [axisEdge] (E12, an evaluated equality): 0 <(0,0),S>, 1 <(1,0),W>, 2 <(1,-1),N>, 3 <(0,-1),E>; index 4 is
<(0,0),S> = axisEdge. So the complete first directed period of Gamma_9 has length 4.

Visit count of EVERY cell in this frozen traversal (`visitCount_eq_count_of_first_return`, cell list of the period
[(0,0), (1,0), (1,-1), (0,-1)]): 1 on each loop8 cell, 0 at every other cell (E13: 4 cells with a positive count on the
box, the loop8 cells; every cell of the period lies in the box and is a loop8 cell (E13, E17), so the count vanishes off
the box too).

Cells of Gamma_9 through either arc (`gammaCell_iff`, Companions.lean:43: GammaCell sigma x iff 0 < visitCount sigma x):
exactly the four loop8 cells. Each loop8 cell has exactly one arc on Gamma_9 (count 1), the arc of its listed entry side
(E16; entry side + its tile mate): (0,0) nwSe {S,E}; (1,0) neSw {W,S}; (1,-1) nwSe {N,W}; (0,-1) neSw {E,N}. The other arc
of each loop8 cell — (0,0) {N,W}; (1,0) {N,E}; (1,-1) {E,S}; (0,-1) {S,W} (E16) — is off Gamma_9 and lies on some other
component of T9, but the CELL is a cell of Gamma_9: `GammaCell` is cellwise. No other cell is a cell of Gamma_9 (in
particular none of the other twelve block cells). Consistency check (not needed): the other Q-orbit of the origin
component, of `cross axisEdge` = <(0,-1), north> (the exit half-edges <(0,-1),N>, <(1,-1),W>, <(1,0),S>, <(0,0),E>), closes
at Q^4, passes the same four loop8 cells, and none of its half-edges is an entry of the listed period (E15).

## (f) The stage-9 odd cells

parity (sigma_9 x) = 1 iff sigma_9 x is 1 or 3 iff x is a loop8 cell (the other block cells: parity 2 = 0; outside the
block: parity 0 = 0). The exact finite list: the four loop8 cells (0,0), (1,0), (1,-1), (0,-1), symbol 3 each (E14 on
the box; outside the box sigma_9 = 0). EVERY one of them is a cell of Gamma_9 (visit count 1 in the frozen stage-9
traversal; E14, E17). No stage-9 odd cell lies off Gamma_9.

## (g) The commission's section 5: a simple complete exclusion

YES: all stage-9 odd cells lie on Gamma_9: forall w, parity (sigma_9 w) = 1 -> GammaCell sigma_9 w.
Exclusion, for EVERY half-edge p: if `AllOddCornerFreeResidual sigma_9 V_9 p`, then the reviewed
`allOddCornerFreeResidual_own_cell` (Stage5ResidualTarget.lean:68) — clause (d) at w = p.cell, s = p.side (p is
curve-connected to itself) and the SECOND conjunct of clause (a) at the same cell — gives parity (sigma_9 p.cell) = 1
and not GammaCell sigma_9 p.cell; the first makes p.cell a loop8 cell, hence GammaCell sigma_9 p.cell; contradiction.
Hence not BlankResidualOccurrence 9 p for every p.
What it uses: the proved equalities of lapIter 8 blank and lapIter 9 blank with the explicit fields (two `lapSymbols`
transitions through `lapIter_succ'`: lap 7 from `lapIter_seven_blank` and the reviewed `visitCount_blankStage7`; lap 8
from the complete lap of sigma_8, closure at 4, first return and its cell list, through
`visitCount_eq_count_of_first_return`); the complete frozen stage-9 period (closure at 4, first return) and its cell list,
giving the visit count of every cell; `gammaCell_iff`; `allOddCornerFreeResidual_own_cell` (clause (d) and conjunct (a)2
at p's own cell only).
Why it covers EVERY half-edge: p's own cell is a cell of K(p) for every p (reflexivity), so no candidate population, no
component enumeration and no bound on where a component extends is needed; a component through the off-Gamma_9 arc of a
loop8 cell still contains that loop8 cell, which is a cell of Gamma_9 (cellwise exclusion, not component inequality).
Remark (not an exclusion): V_9 (the block) is NOT the set of Gamma_9 cells (loop8): the other twelve block cells are
visited and off Gamma_9, so conjuncts (a)1 and (a)2 alone do not clash at every p's own cell; the parity clause (d) is
needed. The geometric investigation stops here: no component of T9 is classified; clauses (b), (c), (e) are not
evaluated (not needed); the lookahead conjuncts (a)3 and (a)4 are not checked—not needed for exclusion.

## (h) Survivors

NONE. There is no candidate at all: the set of half-edges whose own cell is odd and off Gamma_9 is empty. No clause
remains; stage 10 is not needed and nothing about it was constructed, evaluated or reasoned about.

## (i) Expected verdict

B (no occurrence at stage 9): forall p, not BlankResidualOccurrence 9 p. Carried by: clause (d) (all-oddness) together
with the second conjunct of `StageAnchorFree` (off Gamma_9), both at p's own cell, because every stage-9 odd cell is a
cell of Gamma_9. Not used: (a)1 (V_9 is established as data, as the commission's section 4 asks), (b), (c), (e), and the
lookahead conjuncts (a)3, (a)4. A possible symbolic combination with the reviewed `blankResidualOccurrence_lower_bound_nine`
(Stage7ResidualTarget.lean:76, 9 <= r): an occurrence at a return r has 11 <= r (r odd, 9 <= r and r /= 9); this
concerns the returns 1, 3, 5, 7, 9 only, excludes nothing at any later return and authorises no evaluation of stage 11.

## (j) Scratch evaluations (A/own_eval.lean; one round, R1, exit 0; output A/own_eval.out, 106 lines, 0 diagnostics)

Every #eval evaluates only: `itinerary` and the map Q of `tiling` at the explicit fields `blankStage7` (the reviewed
stage-7 field), own8 (= the stage-8 field of (b)) and own9 (= the stage-9 field of (c)); my stand-in `ownLapByCount`
(one lap by the counting rule: sigma x + increment (occurrences of x in the cell list of one period)) applied to
`blankStage7` and own8 ONLY, never to own9; my explicit visited-set formulas ownV7, ownV8, ownV9; the explicit lists
`blankCore`, `blankRing`, `blankCoreTrace` (reviewed lists; `blankCoreTrace` is a reviewed trace of lower stages, used for
comparison) and my lists ownLoop (= loop8), ownTrace8 and ownSides; `tiling`, `rotorOf`, `parity`, `cross`, `Tile.mate` on
explicit cells and sides. Stage range: stages <= 9 (the objects of stages 7, 8 and 9, and the reviewed lower-stage
trace used for comparison). Bounds: first-return searches over the indices 1..1000; listings of one period and its
closing index (5 indices for each of the three fields); Q-orbits of 4 or 5 entries; field and set comparisons on the box
[-8, 7]^2 (256 cells).
- E1: first return of `blankStage7` in 1..1000 -> some 4 (sanity; reviewed length 4).
- E2: on the reviewed itinerary of `blankStage7`, L = 4: (0 < 4, closure, no earlier return) = (true, true, true);
  indices 0-4 equal `blankCoreTrace ++ [axisEdge]` -> true; nonzero counts on the box: 1 at the four core cells; every
  cell of the period in the box -> true.
- E3: stand-in applied to `blankStage7` with L = 4 equals own8 on the box -> true; own8's nonzero cells there: the 16
  block cells, value 2; core and ring inside the box -> true.
- E4: rotor of own8 is `right` iff the cell is a core or ring cell, on the box -> true; 16 such cells.
- E5: first return of own8 in 1..1000 -> some 4.
- E6: on the reviewed itinerary of own8, L = 4: (true, true, true); indices 0-4 listed: <(0,0),S>, <(1,0),W>,
  <(1,-1),N>, <(0,-1),E>, <(0,0),S>; equal to ownTrace8 ++ [axisEdge] -> true; equal to blankCoreTrace ++ [axisEdge] ->
  false.
- E7: counts of the frozen stage-8 period on the box: 1 at (0,-1), (0,0), (1,-1), (1,0), nothing else; the period's cell
  list [(0,0), (1,0), (1,-1), (0,-1)]; all in the box -> true; equal to ownLoop -> true.
- E8: stand-in applied to own8 with L = 4 equals own9 on the box -> true; own9's nonzero cells: 3 at (0,-1), (0,0),
  (1,-1), (1,0); 2 at the other twelve block cells.
- E9: my V8 and V9 (L8 = 4) on the box: 16 and 16 cells, both equal to V7 on the box -> (16, 16, true, true, the block's
  16 cells); every ownLoop cell a core or ring cell -> true.
- E10: `tiling own9 c = tiling own8 c` and `rotorOf (own9 c) = rotorOf (own8 c)` on the box -> (true, true).
- E11: first return of own9 in 1..1000 -> some 4.
- E12: on the reviewed itinerary of own9, L = 4: (true, true, true); indices 0-4 listed (as in E6); equal to
  ownTrace8 ++ [axisEdge] -> true.
- E13: counts of the frozen stage-9 period on the box: 1 at (0,-1), (0,0), (1,-1), (1,0); 4 cells; the period's cell list
  [(0,0), (1,0), (1,-1), (0,-1)]; all in the box -> true.
- E14: odd cells of own9 on the box: exactly (0,-1), (0,0), (1,-1), (1,0), symbol 3, count 1 each.
- E15: the Q-orbit of `cross axisEdge` in `tiling own9`: Q^4 returns to it -> true; it occurs twice among the first 5
  iterates (indices 0 and 4); its 4 entries <(0,-1),N>, <(1,-1),W>, <(1,0),S>, <(0,0),E>; its distinct cells are the 4
  loop8 cells, all with a positive count -> true; disjoint from the entry period -> true.
- E16: per loop8 cell: its stage-9 tile, its entry half-edge in the stage-9 period with the tile mate, and the two other
  sides; listed in (e).
- E17: every odd cell of own9 on the box has a positive count -> true; 4 odd cells; every odd cell of the box is an
  ownLoop cell -> true; every ownLoop cell is odd -> true; every cell of the stage-9 period is an ownLoop cell -> true.
Not evaluated: `lapIter`, `visitedIter`, `visitCount`, `lapSymbols`, `lapVisited` (noncomputable), any term of the walker,
any symbol update of the stage-9 field, any update of a visited set by the stage-9 traversal, any lookahead conjunct,
anything about stage 10. Failures or reruns in Phase 0: no command failed and none was rerun; two corrections of my own
log text, both in A/failures.txt and corrected in place before this note was hashed: F1 (one of the six words, inside a
file name in a clock entry) and N1 (a clock entry that began with a time typed without a reading); one note, N0 (a
preflight grep pattern that missed the verifier's proof-source-scan line; the command exited 0; the line was then read
with the Read tool); one intended non-zero exit (the upstream probe, the designed "no upstream" answer).
