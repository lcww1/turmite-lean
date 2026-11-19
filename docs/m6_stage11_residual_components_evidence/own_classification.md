# Blind derivation and classification at stage 11 of the blank history (milestone m6-stage11-residual-components)

Written by the Claude Opus 5.5 subagent in Phase 0, BEFORE the sealed directory was listed, named in a command or
opened. Working note, not the report. Sources: the repository's definitions and the kernel-checked results through
stage 9 at the baseline 86fff8ba54755d3314eb377f40ee580d590e600b (BlankEarlyStages.lean, Stage3ResidualTarget.lean,
Stage5ResidualTarget.lean, BlankStage67.lean, BlankStage89.lean, Stage9ResidualTarget.lean and the general modules read in
step 2), by hand, and the bounded scratch evaluation A/own_eval.lean (round R1 23:14:28-23:14:35 GMT, exit 0, output
A/own_eval.out, 376 lines, 20 #eval E1-E20 and 11 closed `decide` examples K1-K11, no diagnostic).
Notation: sigma_k := lapIter k blank, V_k := visitedIter k blank emptyVisited, T_k := tiling sigma_k, K(p) := the
half-edges q with T11.CurveConnected p q, Gamma_k := the curve component of axisEdge = <(0,0), south> in T_k, Q := the map
cross o internal of the curve graph (Q^n p = (tiling sigma).curveGraph.power n p). Cells (x, y); neighbour north =
(x, y + 1), east = (x + 1, y), south = (x, y - 1), west = (x - 1, y). oddColour (x, y) is (x + y) % 2 = 1 (Int emod).
core := blankCore = (0,0), (-1,0), (-1,-1), (0,-1); ring := blankRing (the other twelve cells of the block); block := core
and ring = [-2, 1] x [-2, 1]; east := blankEast = (0,0), (1,0), (1,-1), (0,-1) (two core and two ring cells).
My lists (own_eval.lean): west4 := ownThree = (-2,0), (-1,0), (-2,-1), (-1,-1); pair := ownTwo = (0,0), (0,-1);
outer18 := ownOuter18 = (2,1), (2,2), (1,2), (0,2), (-1,2), (-2,2), (-3,2), (-3,1), (-3,0), (-3,-1), (-3,-2), (-3,-3),
(-2,-3), (-1,-3), (0,-3), (1,-3), (2,-3), (2,-2) (eighteen of the twenty cells of the outer ring of [-3, 2] x [-3, 2]: all
but (2,0) and (2,-1)); one20 := ownOne = (1,0), (1,-1) and outer18.

What I knew before this note (disclosure): the brief's rules, its section 3 list of reviewed results (through stage 9)
and its section 4.1 outline (a)-(j); the commission (verdict options A/B/C; its section 3 boundary and gate; its section
4 instruction to check first whether the reviewed `allOddCornerFreeResidual_own_cell` settles stage 11; "Do not assume
the negative pattern from stages 5, 7 and 9 continues. Stage 9 already required a different origin loop, so derive the
new geometry from the authentic fields."); the record's header (the orchestrating session's disclosure: from the
reviewed stage-9 results it began to form the stage-10 symbol on `blankEast` (3 + 1 in `Fin 4`) and stopped; it
determined nothing else about stage 10 or later); the previous milestone's report, blind classification and tools
(stage 9); the docstrings and statements of the reviewed modules read in step 2; and the context the harness displayed to
me at launch: the orchestrating session's project notes (about the app repository) and the index of its memory notes
(which names this milestone's commission, the reviewed stage-9 facts and repository counts); neither holds a stage-10 or
stage-11 fact, and I did not open the directory they come from. The brief repeats the commission's suggested module
names and says that the fixed module names, the fixed statements and the expected verdict are sealed; it states no
stage-10/11 fact. Nothing below comes from the sealed directory (not
listed, not named, not opened). No stage-10/11 fact below is inferred by analogy with an earlier stage: each is derived
from the definitions and the reviewed identities and checked by a bounded evaluation on my explicit fields; the frozen
stage-10 and stage-11 periods (44 and 20) are new geometry, evaluated, not assumed. Nothing about any stage beyond 11 is
formed: no lap is applied to the stage-11 field, no visited set is updated by the stage-11 traversal, and neither
lookahead conjunct is evaluated.

## (a) The exact target

`BlankResidualOccurrence 11 p` (Stage3ResidualTarget.lean:41) is `11 % 2 = 1 /\ AllOddCornerFreeResidual sigma_11 V_11 p`;
the first conjunct holds (11 % 2 = 1). `AllOddCornerFreeResidual sigma_11 V_11 p` (Stage3ResidualTarget.lean:33) is the
conjunction:
- (a) `StageAnchorFree sigma_11 V_11 p` (ComponentToggle.lean:346): `forall (w : Cell) (s : Side), T11.CurveConnected p
  <w, s> -> V_11 w = true /\ not GammaCell sigma_11 w /\ not GammaCell (lapSymbols sigma_11) w /\
  not CompanionCell (lapSymbols sigma_11) w`. For every cell w carrying a half-edge of K(p):
  1. `V_11 w = true`: visited at stage 11 -- a STAGE-11 statement;
  2. `not GammaCell sigma_11 w`: no side of w on Gamma_11, i.e. off Gamma_11 through EITHER arc (`GammaCell`,
     Companions.lean:38) -- a STAGE-11 statement;
  3. `not GammaCell (lapSymbols sigma_11) w`: off the origin curve of the field after lap 11 (Gamma_12) -- refers to
     STAGE 12 (lookahead);
  4. `not CompanionCell (lapSymbols sigma_11) w` (Companions.lean:41): off the companions attached by the lap of the field
     `lapSymbols sigma_11` (the stage-12 field; `AttachedAt`, `OnCompanion`, Companions.lean:30, 34; components of the
     stage-12 tiling) -- refers to STAGE 12 (lookahead).
- (b) `not MeetsLine T11 p` (AxisIncidence.lean:48): no q in K(p) is `OnMirrorLine` ((midpoint q).2 = -1,
  AxisEdges.lean:56: the south side of a row-0 cell or the north side of a row-(-1) cell).
- (c) `forall q, T11.CurveConnected p q -> AboveLine q` (AxisEdges.lean:219: 0 <= q.cell.2).
- (d) `forall w s, T11.CurveConnected p <w, s> -> parity (sigma_11 w) = 1`.
- (e) `forall w s, T11.CurveConnected p <w, s> -> not IsCornerCell V_11 w` (CornerCells.lean:28: w in V_11 and the
  neighbours of w on two adjacent sides absent from V_11).
Stage-11 statements: the parity of the index, (a)1, (a)2, (b), (c), (d), (e) -- these are the commission's five
current-stage conditions (visited; off Gamma_11; mirror line and upper half-plane; odd; not a corner of V_11). Referring
to stage 12: (a)3 and (a)4 only. p's own cell is always a cell of K(p): `T11.CurveConnected p <p.cell, p.side>` is
`.refl p` (structure eta).

## (b) Lap 9 and the stage-10 field at every cell

sigma_9 = `blankStage9` (`lapIter_nine_blank`, BlankStage89.lean:123): 3 on east, 2 on the other twelve block cells, 0 at
every other cell (BlankStage89.lean:53). Its complete frozen traversal (reviewed): `exists_lap_blankStage9`
(BlankStage89.lean:131), length 4; `itinerary_blankStage9_trace` (BlankStage89.lean:128): indices 0-4 are
`blankEastTrace ++ [axisEdge]`. Visit count of EVERY cell in lap 9, the lap of sigma_9 (`visitCount_blankStage9`,
BlankStage89.lean:135): 1 on east, 0 elsewhere. (E1, E2 re-evaluate this as a sanity check: first return 4; the listing;
counts 1 exactly on the four east cells of the box.)

Stage 10: `lapIter_succ' 9 blank` (Returns.lean:112) gives sigma_10 = `lapSymbols sigma_9` = `lapSymbols blankStage9`, and
`lapSymbols sigma x = sigma x + increment (visitCount sigma x)` (Lap.lean:84). Closed `Fin 4` arithmetic, cell by cell
(K1-K3, kernel-checked by `decide` in the scratch file):
- x in east ((0,0), (1,0), (1,-1), (0,-1)): (3 : Fin 4) + increment 1 = 0;
- x in the block but not in east (twelve cells: the core cells (-1,0), (-1,-1) and the ring cells (1,1), (0,1), (-1,1),
  (-2,1), (-2,0), (-2,-1), (-2,-2), (-1,-2), (0,-2), (1,-2)): (2 : Fin 4) + increment 0 = 2;
- every other cell: (0 : Fin 4) + increment 0 = 0.
So sigma_10 x = (if x in east then 0 else if x in core or x in ring then 2 else 0): the value 2 on the twelve block cells
off east, the value 0 at every other cell (the four east cells included). Scratch E3: the counting-rule stand-in applied
to `blankStage9` (L = 4) equals this field (my own10) on the box [-8, 7]^2; its nonzero cells there are exactly the twelve
cells, value 2. Outside the box both vanish (blankStage9 is nonzero on sixteen cells of the box only, the block (E2), and
the cells of the stage-9 period are the east cells, in the box (E2)).

## (c) Stage 10: tiling, complete lap 10, visit counts; the stage-11 field at every cell

Tiling: `rotorOf` (Symbols.lean:34) is `right` on 2 and `left` on 0, so T10 has rotor `right` exactly on the twelve block
cells off east and `left` at every other cell, the east cells included (E4: exactly those 12 cells on the box; off the box
sigma_10 = 0). The tile is `Tile.ofRotor (oddColour x)` of the rotor (TruchetTiles.lean:40, 48): an even cell carries
neSw (N-E, S-W) with `left` and nwSe (N-W, S-E) with `right`; an odd cell nwSe with `left` and neSw with `right`.

Frozen itinerary (`itinerary`, Itinerary.lean:30) of sigma_10, by hand (each step: exit through the tile mate, then cross
to the neighbour), indices 0-43 (my ownTrace10):
 0 <(0,0),S>    1 <(-1,0),E>   2 <(-1,1),S>   3 <(0,1),W>    4 <(0,0),N>    5 <(1,0),W>    6 <(1,1),S>    7 <(2,1),W>
 8 <(2,2),S>    9 <(1,2),E>   10 <(1,1),N>   11 <(0,1),E>   12 <(0,2),S>   13 <(-1,2),E>  14 <(-1,1),N>  15 <(-2,1),E>
16 <(-2,2),S>  17 <(-3,2),E>  18 <(-3,1),N>  19 <(-2,1),W>  20 <(-2,0),N>  21 <(-3,0),E>  22 <(-3,-1),N> 23 <(-2,-1),W>
24 <(-2,-2),N> 25 <(-3,-2),E> 26 <(-3,-3),N> 27 <(-2,-3),W> 28 <(-2,-2),S> 29 <(-1,-2),W> 30 <(-1,-3),N> 31 <(0,-3),W>
32 <(0,-2),S>  33 <(1,-2),W>  34 <(1,-3),N>  35 <(2,-3),W>  36 <(2,-2),S>  37 <(1,-2),E>  38 <(1,-1),S>  39 <(0,-1),E>
40 <(0,-2),N>  41 <(-1,-2),E> 42 <(-1,-1),S> 43 <(0,-1),W>;  index 44 is <(0,0),S> = axisEdge.
Bounded first-return search over the indices 1..1000 returns 44 (E5); on the reviewed `itinerary`: 0 < 44, closure
`itinerary sigma_10 44 = axisEdge`, no return at 1..43 (E6); indices 0-44 equal ownTrace10 ++ [axisEdge] (E6, an
evaluated equality). So lap 10, the complete first directed period (closure, first return = minimality), has length 44
(`exists_lap_of_first_return`, LapTrace.lean:37). This is not the stage-9 loop (`blankEastTrace`, period 4): the stage-10
origin curve is new geometry, derived from the stage-10 field.

Visit count of EVERY cell in lap 10 (`visitCount_eq_count_of_first_return`, LapTrace.lean:42, with the cell list of one
period): 2 on ten cells -- (0,0), (0,1), (-1,1), (1,1), (-2,1), (-2,-2), (-1,-2), (0,-2), (1,-2), (0,-1); 1 on twenty-four
cells -- the six block cells (-1,0), (1,0), (-2,0), (-2,-1), (-1,-1), (1,-1) and the eighteen outer18 cells; 0 at every other
cell (E7: 34 cells with a positive count on the box, 10 of them with count 2, the counts summing to 44; every cell of the
period lies in the box, so the count vanishes off the box). Lap 10 passes all sixteen block cells and eighteen of the
twenty cells of the outer ring of [-3, 2]^2 (not (2,0), not (2,-1)).

Stage 11: `lapIter_succ' 10 blank` gives sigma_11 = `lapSymbols sigma_10`. Closed `Fin 4` arithmetic (K4-K7):
- block cells off east with count 2, i.e. (-2,1), (-1,1), (0,1), (1,1), (-2,-2), (-1,-2), (0,-2), (1,-2): 2 + increment 2 = 0;
- block cells off east with count 1, i.e. west4 = (-2,0), (-1,0), (-2,-1), (-1,-1): 2 + increment 1 = 3;
- east cells with count 2, i.e. pair = (0,0), (0,-1): 0 + increment 2 = 2;
- east cells with count 1, i.e. (1,0), (1,-1): 0 + increment 1 = 1;
- the eighteen outer18 cells (symbol 0, count 1): 0 + increment 1 = 1;
- every other cell (symbol 0, count 0): 0 + increment 0 = 0.
So sigma_11 x = (if x in west4 then 3 else if x in pair then 2 else if x in one20 then 1 else 0): 3 on the four west4 cells,
2 on the two pair cells, 1 on the twenty one20 cells, 0 at every other cell (my own11). Scratch E8: the stand-in applied
to my sigma_10 (L = 44) equals own11 on the box (its nonzero cells there: 4 with symbol 3, 2 with symbol 2, 20 with symbol
1); outside the box both vanish (sigma_10 is 0 there and the lap-10 period's cells lie in the box).

## (d) The visited sets V_10 and V_11

V_9 x = true iff x in core or x in ring (`visitedIter_nine_blank`, BlankStage89.lean:164).
V_10 = `lapVisited (lapIter 9 blank) V_9` (`visitedIter_succ' 9`, Returns.lean:117), and `lapVisited sigma V x =
V x || decide (0 < visitCount sigma x)` (Lap.lean:88); with the lap-9 visit counts (1 on east, 0 elsewhere) and east
inside the block (E9): V_10 x = (core or ring) || east = (core or ring). So V_10 = the sixteen cells of the block, exactly.
V_11 = `lapVisited (lapIter 10 blank) V_10` (`visitedIter_succ' 10`); with the lap-10 visit counts (positive exactly on the
34 cells of (c): the block and outer18): V_11 x = (core or ring) || (block or outer18) = (core or ring or outer18). So V_11
= the sixteen block cells and the eighteen outer18 cells, 34 cells, exactly. E9: 16 and 34 cells on the box; V_10 equals
V_9 on the box; V_11 equals (core or ring or outer18) on the box; the cells of V_11 off the block are exactly outer18;
outside the box V_9 is false and both lap counts vanish. Unvisited at stage 11: every cell outside block and outer18, in
particular (2,0), (2,-1) and every cell outside [-3, 2]^2. Derived through the reviewed updates, not from the symbol
support (the support of sigma_11, 26 cells, is not V_11: the eight block cells of symbol 0 are visited).

## (e) Stage 11, FROZEN: tiling, the complete first directed period of Gamma_11, visit counts, cells of Gamma_11

Tiling: rotor `right` exactly on west4 (symbol 3) and pair (symbol 2), six cells; `left` at every other cell (E10: exactly
those 6 cells on the box; off the box sigma_11 = 0). No symbol update is formed: the stage-11 traversal below is frozen
geometry.

Frozen itinerary of sigma_11, by hand, indices 0-19 (my ownTrace11):
 0 <(0,0),S>    1 <(1,0),W>    2 <(1,1),S>    3 <(0,1),E>    4 <(0,0),N>    5 <(-1,0),E>   6 <(-1,1),S>   7 <(-2,1),E>
 8 <(-2,0),N>   9 <(-3,0),E>  10 <(-3,-1),N> 11 <(-2,-1),W> 12 <(-2,-2),N> 13 <(-1,-2),W> 14 <(-1,-1),S> 15 <(0,-1),W>
16 <(0,-2),N>  17 <(1,-2),W>  18 <(1,-1),S>  19 <(0,-1),E>;  index 20 is <(0,0),S> = axisEdge.
Bounded first-return search over the indices 1..1000 returns 20 (E11); on the reviewed `itinerary`: 0 < 20, closure
`itinerary sigma_11 20 = axisEdge`, no return at 1..19 (E12); indices 0-20 equal ownTrace11 ++ [axisEdge] (E12). So the
complete first directed period of Gamma_11 has length 20.

Visit count of EVERY cell in this frozen traversal (`visitCount_eq_count_of_first_return`, cell list of the period): 2 on
pair ((0,0), (0,-1)); 1 on sixteen cells -- (1,0), (1,1), (0,1), (-1,0), (-1,1), (-2,1), (-2,0), (-3,0), (-3,-1), (-2,-1),
(-2,-2), (-1,-2), (-1,-1), (0,-2), (1,-2), (1,-1); 0 at every other cell (E13: 18 cells with a positive count on the box, 2
with count 2; every cell of the period lies in the box).
Cells of Gamma_11 through either arc (`gammaCell_iff`, Companions.lean:43: GammaCell sigma x iff 0 < visitCount sigma x):
exactly these 18 cells. Consistency check (not needed): the other Q-orbit of the origin component, of `cross axisEdge`,
closes at Q^20 with no earlier return, passes the same 18 cells, and none of its half-edges is an entry of the listed
period (E20).

## (f) The stage-11 odd cells

parity (sigma_11 x) = 1 iff sigma_11 x is 1 or 3 iff x is a west4 cell (symbol 3) or a one20 cell (symbol 1); every other
cell has symbol 0 or 2. The exact finite list, 24 cells (E14 on the box; outside the box sigma_11 = 0), with the count in
the frozen stage-11 traversal:
- ON Gamma_11 (count 1), 8 cells: (-2,0), (-1,0), (-2,-1), (-1,-1) (symbol 3); (1,0), (1,-1), (-3,0), (-3,-1) (symbol 1);
- OFF Gamma_11 (count 0), 16 cells, all symbol 1 (E15; equal, both ways, to my list ownCandidates): (2,1), (2,2), (1,2),
  (0,2), (-1,2), (-2,2), (-3,2), (-3,1), (-3,-2), (-3,-3), (-2,-3), (-1,-3), (0,-3), (1,-3), (2,-3), (2,-2).

## (g) The commission's section 4, in its order

1. The own-cell lemma does NOT settle stage 11: 16 stage-11 odd cells lie off Gamma_11 ((f), E15). So the shortcut
   "every odd stage-11 cell lies on Gamma_11" is false at stage 11 and the population must be presented.
2. Candidate presentation: the 16 odd cells off Gamma_11 of (f) and all their incident half-edges: the 64 half-edges
   <c, s>, c one of the 16 cells, s in {N, E, S, W}. Coverage of every possible target representative: if
   `AllOddCornerFreeResidual sigma_11 V_11 p` (in particular if `BlankResidualOccurrence 11 p`), the reviewed
   `allOddCornerFreeResidual_own_cell` (Stage5ResidualTarget.lean:68) -- clause (d) at w = p.cell, s = p.side and the
   SECOND conjunct of clause (a) at the same cell, by reflexivity -- gives parity (sigma_11 p.cell) = 1 and
   not GammaCell sigma_11 p.cell; by the field at every cell ((c)) and the frozen visit counts at every cell ((e)), p.cell
   is one of the 16 cells, and p = <p.cell, p.side> (eta) is one of the 64. No identification of duplicate representatives
   and no mirror identification is used: each of the 64 half-edges is excluded on its own below; the grouping into loops
   is descriptive only.
3. The components (complete membership, evaluated; scratch, not kernel-checked): for each of the 64 half-edges p, in T11,
   Q^4 p = p with no return at 1, 2, 3; Q^4 (cross p) = cross p; the two 4-iterate orbits hold 8 distinct half-edges on 4
   distinct cells, the four cells around one lattice vertex (E16). By the reviewed `connected_iff_two_orbits`
   (OrbitCorrespondence.lean:153) and `orbit_iff_period_representatives` (FiniteCycles.lean:72), K(p) is exactly those 8
   half-edges (both directed orbits, each closed by an explicit period). The 64 half-edges lie on 18 distinct such loops
   (E17). Loop of a candidate half-edge, by the tile rule (all 16 candidate cells carry rotor `left`): even cell (x, y):
   N, E on the loop around (x + 1/2, y + 1/2), S, W on the loop around (x - 1/2, y - 1/2); odd cell: N, W on the loop around
   (x - 1/2, y + 1/2), S, E on the loop around (x + 1/2, y - 1/2) -- checked against E17's per-loop counts and E18/E19's
   cells by a text check of own_eval.out (all 64 consistent, tallies equal).
4. The failing clause per class. The 18 loops (named by the vertex v; the SW cell of the four), each with its four cells
   as (cell: sigma_11, V_11, frozen stage-11 count), its candidate half-edges, the even cells (clause (d) fails there) and,
   as an alternative not needed, the cells where (a)1 (unvisited) or (a)2 (on Gamma_11) fails:
   L1  v (3/2, 3/2), SW (1,1): (1,1): 0, V, 1; (2,1): 1, V, 0; (2,2): 1, V, 0; (1,2): 1, V, 0. Half-edges: (2,1) N, W;
       (2,2) S, W; (1,2) S, E (6). Even: (1,1). Alternative: (1,1) on Gamma_11.
   L2  v (5/2, 1/2), SW (2,0): (2,0): 0, unV, 0; (3,0): 0, unV, 0; (3,1): 0, unV, 0; (2,1): 1, V, 0. Half-edges: (2,1) S, E
       (2). Even: (2,0), (3,0), (3,1). Alternative: (2,0), (3,0), (3,1) unvisited.
   L3  v (5/2, 5/2), SW (2,2): (2,2): 1, V, 0; (3,2), (3,3), (2,3): 0, unV, 0. Half-edges: (2,2) N, E (2). Even and
       unvisited: (3,2), (3,3), (2,3).
   L4  v (1/2, 5/2), SW (0,2): (0,2): 1, V, 0; (1,2): 1, V, 0; (1,3), (0,3): 0, unV, 0. Half-edges: (1,2) N, W; (0,2) N, E
       (4). Even and unvisited: (1,3), (0,3).
   L5  v (-1/2, 3/2), SW (-1,1): (-1,1): 0, V, 1; (0,1): 0, V, 1; (0,2): 1, V, 0; (-1,2): 1, V, 0. Half-edges: (0,2) S, W;
       (-1,2) S, E (4). Even: (-1,1), (0,1). Alternative: (-1,1), (0,1) on Gamma_11.
   L6  v (-3/2, 5/2), SW (-2,2): (-2,2): 1, V, 0; (-1,2): 1, V, 0; (-1,3), (-2,3): 0, unV, 0. Half-edges: (-1,2) N, W;
       (-2,2) N, E (4). Even and unvisited: (-1,3), (-2,3).
   L7  v (-5/2, 3/2), SW (-3,1): (-3,1): 1, V, 0; (-2,1): 0, V, 1; (-2,2): 1, V, 0; (-3,2): 1, V, 0. Half-edges: (-2,2) S,
       W; (-3,2) S, E; (-3,1) N, E (6). Even: (-2,1). Alternative: (-2,1) on Gamma_11.
   L8  v (-7/2, 5/2), SW (-4,2): (-4,2): 0, unV, 0; (-3,2): 1, V, 0; (-3,3), (-4,3): 0, unV, 0. Half-edges: (-3,2) N, W (2).
       Even and unvisited: (-4,2), (-3,3), (-4,3).
   L9  v (-7/2, 1/2), SW (-4,0): (-4,0): 0, unV, 0; (-3,0): 1, V, 1; (-3,1): 1, V, 0; (-4,1): 0, unV, 0. Half-edges: (-3,1)
       S, W (2). Even and unvisited: (-4,0), (-4,1). Alternative also: (-3,0) on Gamma_11.
   L10 v (-7/2, -3/2), SW (-4,-2): (-4,-2): 0, unV, 0; (-3,-2): 1, V, 0; (-3,-1): 1, V, 1; (-4,-1): 0, unV, 0. Half-edges:
       (-3,-2) N, W (2). Even and unvisited: (-4,-2), (-4,-1). Alternative also: (-3,-1) on Gamma_11.
   L11 v (-5/2, -5/2), SW (-3,-3): (-3,-3): 1, V, 0; (-2,-3): 1, V, 0; (-2,-2): 0, V, 1; (-3,-2): 1, V, 0. Half-edges:
       (-3,-2) S, E; (-3,-3) N, E; (-2,-3) N, W (6). Even: (-2,-2). Alternative: (-2,-2) on Gamma_11.
   L12 v (-7/2, -7/2), SW (-4,-4): (-4,-4), (-3,-4), (-4,-3): 0, unV, 0; (-3,-3): 1, V, 0. Half-edges: (-3,-3) S, W (2).
       Even and unvisited: (-4,-4), (-3,-4), (-4,-3).
   L13 v (-3/2, -7/2), SW (-2,-4): (-2,-4), (-1,-4): 0, unV, 0; (-1,-3): 1, V, 0; (-2,-3): 1, V, 0. Half-edges: (-2,-3) S,
       E; (-1,-3) S, W (4). Even and unvisited: (-2,-4), (-1,-4).
   L14 v (-1/2, -5/2), SW (-1,-3): (-1,-3): 1, V, 0; (0,-3): 1, V, 0; (0,-2): 0, V, 1; (-1,-2): 0, V, 1. Half-edges:
       (-1,-3) N, E; (0,-3) N, W (4). Even: (0,-2), (-1,-2). Alternative: (0,-2), (-1,-2) on Gamma_11.
   L15 v (1/2, -7/2), SW (0,-4): (0,-4), (1,-4): 0, unV, 0; (1,-3): 1, V, 0; (0,-3): 1, V, 0. Half-edges: (0,-3) S, E;
       (1,-3) S, W (4). Even and unvisited: (0,-4), (1,-4).
   L16 v (3/2, -5/2), SW (1,-3): (1,-3): 1, V, 0; (2,-3): 1, V, 0; (2,-2): 1, V, 0; (1,-2): 0, V, 1. Half-edges: (1,-3) N,
       E; (2,-3) N, W; (2,-2) S, W (6). Even: (1,-2). Alternative: (1,-2) on Gamma_11.
   L17 v (5/2, -7/2), SW (2,-4): (2,-4), (3,-4), (3,-3): 0, unV, 0; (2,-3): 1, V, 0. Half-edges: (2,-3) S, E (2). Even and
       unvisited: (2,-4), (3,-4), (3,-3).
   L18 v (5/2, -3/2), SW (2,-2): (2,-2): 1, V, 0; (3,-2), (3,-1), (2,-1): 0, unV, 0. Half-edges: (2,-2) N, E (2). Even and
       unvisited: (3,-2), (3,-1), (2,-1).
   Totals: 6 + 2 + 2 + 4 + 4 + 4 + 6 + 2 + 2 + 2 + 6 + 2 + 4 + 4 + 4 + 6 + 2 + 2 = 64 half-edges.
   The connection, for EACH of the 64 half-edges p (E18): the cell of Q^n p, with the least n in {0, 1, 2, 3} for which it
   is even (n is never 0: the candidate cells are odd); `T11.CurveConnected p (Q^n p)` is the reviewed `connected_power`
   (OrbitCorrespondence.lean:141), and Q^n p = <(Q^n p).cell, (Q^n p).side> (eta) gives the form <w, s> of clause (d).
   Per candidate cell, sides N, E, S, W: n and the even cell:
   (2,1): 1 (1,1); 1 (2,0); 1 (3,1); 3 (1,1).        (2,2): 1 (3,2); 1 (2,3); 2 (1,1); 2 (1,1).
   (1,2): 2 (0,3); 1 (1,1); 3 (1,1); 1 (1,3).        (0,2): 2 (1,3); 1 (0,3); 2 (-1,1); 1 (0,1).
   (-1,2): 2 (-2,3); 1 (-1,1); 2 (0,1); 1 (-1,3).    (-2,2): 2 (-1,3); 1 (-2,3); 3 (-2,1); 1 (-2,1).
   (-3,2): 1 (-4,2); 2 (-2,1); 2 (-2,1); 1 (-3,3).   (-3,1): 1 (-2,1); 3 (-2,1); 1 (-4,1); 2 (-4,0).
   (-3,-2): 1 (-4,-2); 3 (-2,-2); 1 (-2,-2); 2 (-4,-1). (-3,-3): 2 (-2,-2); 2 (-2,-2); 1 (-4,-3); 1 (-3,-4).
   (-2,-3): 3 (-2,-2); 1 (-2,-4); 2 (-1,-4); 1 (-2,-2). (-1,-3): 2 (0,-2); 1 (-1,-2); 2 (-2,-4); 1 (-1,-4).
   (0,-3): 2 (-1,-2); 1 (0,-4); 2 (1,-4); 1 (0,-2).  (1,-3): 3 (1,-2); 1 (1,-2); 2 (0,-4); 1 (1,-4).
   (2,-3): 2 (1,-2); 1 (2,-4); 1 (3,-3); 2 (1,-2).   (2,-2): 1 (3,-2); 1 (2,-1); 1 (1,-2); 3 (1,-2).
   Every even cell met has symbol 0 (E17). The alternative (E19; not needed): the least n for which the cell of Q^n p is
   unvisited or a cell of Gamma_11 -- the same n and cell as E18 for 62 of the 64 half-edges; for (-3,1) W and (-3,-2) W it
   is n = 1 at the Gamma_11 cells (-3,0) and (-3,-1) respectively. In 6 loops (L1, L5, L7, L11, L14, L16) only (a)2
   fails among (a)1/(a)2, in 10 loops (L2, L3, L4, L6, L8, L12, L13, L15, L17, L18) only (a)1, in 2 loops (L9, L10)
   both.
5. Condition table (all 18 candidate classes; the clause used for the exclusion first):
   | clause of the target at p (cells of K(p)) | status for the 64 candidate half-edges (18 loops) | by |
   | (d) odd parity at every cell of K(p) | FAILS for every class: an even cell (symbol 0) on every loop | E17, E18 |
   | (d) and (a)2 at p's OWN cell | used for the population: own cell odd and off Gamma_11 | own-cell lemma, (f) |
   | (a)1 every cell visited (V_11) | also fails in 12 loops (alternative; not needed) | E17, E19 |
   | (a)2 no cell a cell of Gamma_11 | also fails in 8 loops (alternative; not needed) | E17, E19 |
   | (a)3 off Gamma_12 | not checked--not needed for exclusion; stage 12 not constructed | -- |
   | (a)4 off the companions attached by lap 12 | not checked--not needed for exclusion | -- |
   | (b) mirror-line avoidance, `MeetsLine` | not checked--not needed for exclusion | -- |
   | (c) the upper half-plane, `AboveLine` | not checked--not needed for exclusion | -- |
   | (e) corner-freeness, `IsCornerCell` | not checked--not needed for exclusion | -- |
   No condition marked as not checked is presented as true or false.

## (h) Survivors

NONE. No candidate satisfies every stage-11 condition: every one of the 18 candidate components (all 64 candidate
half-edges) contains a cell of even stage-11 symbol, so clause (d) fails (and, independently, (a)1 or (a)2 fails on
every loop). The gate of the commission's section 3 is NOT reached: lap 11 is not applied, and nothing about stage 12 was
constructed, evaluated or reasoned about (the two lookahead conjuncts are only named in (a)).

## (i) Expected verdict

B (no occurrence at stage 11): forall p, not BlankResidualOccurrence 11 p. Carried by: clause (d) (all-oddness) -- at
p's own cell together with the second conjunct of `StageAnchorFree` (off Gamma_11) through the reviewed
`allOddCornerFreeResidual_own_cell`, which confines p to the 64 candidate half-edges, and then at an even cell of K(p),
the cell of Q^n p with n in {1, 2, 3} (E18), connected by `connected_power`. The excluding cells are the even cells of the
18 loops listed in (g)4 (symbol 0: the Gamma_11 cells (1,1), (-1,1), (0,1), (-2,1), (-2,-2), (0,-2), (-1,-2), (1,-2) of
symbol 0, and unvisited cells of symbol 0, off V_11). Not used: (a)1 anywhere and (a)2 beyond p's own cell (on every loop
(a)1 or (a)2 also fails, evaluated as an alternative), (b), (c), (e), and the lookahead conjuncts (a)3, (a)4. A possible symbolic combination
with the reviewed `blankResidualOccurrence_lower_bound_eleven` (Stage9ResidualTarget.lean:81, 11 <= r): an occurrence at a
return r has 13 <= r (r odd, 11 <= r and r /= 11); this concerns the returns 1, 3, 5, 7, 9, 11 only, excludes nothing at
any later return and authorises no evaluation of stage 13.

## (j) Scratch evaluations (A/own_eval.lean; one round, R1, exit 0; output A/own_eval.out, 376 lines, 0 diagnostics)

Every #eval evaluates only: `itinerary` and the map Q of `tiling` and its iterates (`curveGraph`, `Q`, `power`) at the
explicit fields `blankStage9` (the reviewed stage-9 field), own10 (= the stage-10 field of (b)) and own11 (= the stage-11
field of (c)); my stand-in `ownLapByCount` (one lap by the counting rule: sigma x + increment (occurrences of x in the cell
list of one period)) applied to `blankStage9` (L = 4) and own10 (L = 44) ONLY, never to own11; my explicit visited-set
formulas ownV9, ownV10, ownV11 (ownV11 uses the lap-10 counts; there is no visited-set formula beyond it); the explicit
lists `blankCore`, `blankRing`, `blankEast`, `blankEastTrace` (reviewed; `blankEastTrace` is the reviewed stage-9 trace,
used in E2 for comparison) and my lists ownThree, ownTwo, ownOuter18, ownOne, ownTrace10, ownTrace11, ownCandidates,
ownCandidateHalfEdges, ownSides; `tiling`, `rotorOf`, `parity`, `cross`, `increment`, `axisEdge` on explicit cells, sides
and symbols. Stage range: stages <= 11 (the objects of stages 9, 10 and 11, the stage-11 objects as frozen geometry only).
A mechanical listing of the names in the code of own_eval.lean (outside comments, import and open lines; python3 -I,
23:17:35): heads Bool, Cell, HalfEdge.cell, Int, LatticeHalfEdge, List, List.range, Nat, Option, Rotor.right, Side,
Side.east, Side.north, Side.south, Side.west, Symbol, SymbolField, axisEdge, blankCore, blankEast (also as blankEast.all),
blankEastTrace, blankRing, blankStage9, cross, increment, itinerary, min, parity, rotorOf, tiling; after a dot Q, all, cell, contains, count,
curveGraph, east, eraseDups, filter, find?, flatMap, foldl, isSome, length, map, north, power, range, right, side, south,
toNat, west; numeric projections .1/.2 on cell pairs in ownSW and ownAround (23:17:47); my 28 own definitions; 20 #eval
and 11 example commands. No other declaration of the repository is named in its code.
Bounds: first-return searches over the indices 1..1000 (E1, E5, E11); listings of one period and its closing index (5,
45 and 21 indices: E2, E6, E12); Q-orbits of at most 21 iterates (E16, E20); field, count and set comparisons on the box
[-8, 7]^2 (256 cells); the 64 candidate half-edges, 4 iterates each (E16-E19).
- K1-K11 (examples, `decide`, kernel-checked, no diagnostic): (3 : Fin 4) + increment 1 = 0; 2 + increment 0 = 2;
  0 + increment 0 = 0; 2 + increment 2 = 0; 2 + increment 1 = 3; 0 + increment 2 = 2; 0 + increment 1 = 1; parity 3 = 1,
  parity 1 = 1, parity 2 = 0, parity 0 = 0.
- E1: first return of `blankStage9` in 1..1000 -> some 4 (sanity; reviewed length 4).
- E2: on the reviewed itinerary of `blankStage9`, L = 4: (true, true, true); indices 0-4 equal blankEastTrace ++ [axisEdge]
  -> true; counts on the box: 1 at (0,-1), (0,0), (1,-1), (1,0); all period cells in the box -> true; 16 nonzero cells of
  blankStage9 on the box; east, core and ring inside the box -> true.
- E3: stand-in applied to `blankStage9`, L = 4, equals own10 on the box -> true; own10's nonzero cells: the 12 block cells
  off east, value 2.
- E4: rotor of own10 is `right` iff the cell is a block cell off east, on the box -> true; 12 such cells.
- E5: first return of own10 in 1..1000 -> some 44.
- E6: on the reviewed itinerary of own10, L = 44: (true, true, true); indices 0-44 equal ownTrace10 ++ [axisEdge] -> true;
  ownTrace10 has 44 entries.
- E7: counts of the frozen stage-10 period on the box: 34 cells with a positive count (listed in (c)), 10 with count 2,
  the counts summing to 44; all period cells in the box -> true; the ten count-2 cells as in (c).
- E8: stand-in applied to own10, L = 44, equals own11 on the box -> true; own11's nonzero cells: 3 at the four west4 cells,
  2 at (0,-1), (0,0), 1 at the twenty one20 cells; my lists inside the box -> true.
- E9: V10 and V11 (L10 = 44) on the box: 16 and 34 cells; V10 = V9 on the box -> true; V11 = core or ring or outer18 on the
  box -> true; the cells of V11 off V9: exactly the eighteen outer18 cells; every east cell in V9 -> true.
- E10: rotor of own11 is `right` iff the cell is in west4 or pair, on the box -> true; 6 such cells.
- E11: first return of own11 in 1..1000 -> some 20.
- E12: on the reviewed itinerary of own11, L = 20: (true, true, true); indices 0-20 equal ownTrace11 ++ [axisEdge] -> true;
  ownTrace11 has 20 entries.
- E13: counts of the frozen stage-11 period on the box: 18 cells with a positive count (listed in (e)), 2 with count 2
  ((0,-1), (0,0)); all period cells in the box -> true.
- E14: the odd cells of own11 on the box with symbol and frozen stage-11 count: the 24 cells of (f); 24.
- E15: the odd cells with count 0 on the box: the 16 cells of (f); 16; all in ownCandidates -> true; every ownCandidates
  cell odd with count 0 -> true; 16.
- E16: (64, true, true, true, true, true): 64 candidate half-edges; Q^4 p = p for each; Q^4 (cross p) = cross p for each; no
  return of p at n = 1, 2, 3; 8 distinct half-edges in the two 4-iterate orbits; 4 distinct cells, the four around the
  vertex north-east of their SW cell.
- E17: 18 loops; per loop the candidate count and the four cells with (symbol, parity, V11, count), as in (g)4.
- E18: all 64 have an even cell at some Q^n p, n < 4 -> true; per half-edge (n, cell) as in (g)4.
- E19: all 64 have an unvisited or Gamma_11 cell at some Q^n p, n < 4 -> true; per half-edge (n, cell) (see (g)4).
- E20: the Q-orbit of cross axisEdge in T11: Q^20 closes it -> true; no earlier return in 1..19 -> true; its distinct cells
  are the 18 cells of (e), all with a positive count -> true; 18; none of its 20 half-edges is an entry of the period ->
  true.
After R1, two python3 -I text checks read own_eval.lean or own_eval.out only (no Lean): the identifier listings above
(23:17:19, superseded by the complete listing of 23:17:35 and 23:17:47) and the check of the loop rule of (g)3 against
E17-E19 (23:18:41: all 64 consistent; per-loop tallies equal E17's counts; E18 and E19 differ exactly at (-3,1) W and
(-3,-2) W).
Not evaluated: `lapIter`, `visitedIter`, `visitCount`, `lapSymbols`, `lapVisited` (noncomputable), any term of the walker,
any symbol update of the stage-11 field, any update of a visited set by the stage-11 traversal, any lookahead conjunct,
clauses (b), (c), (e), anything about stage 12 or later. Failures or reruns in Phase 0: no command failed and none was
rerun; F1 (one of the six words, inside a file name, in two of my clock entries; corrected in place, A/failures.txt);
note N1 (in the R1 command the scan of own_eval.lean did not gate the compile; it printed no hit). Rule breach noticed by
me: B1 -- one assistant message carried three Edit calls on this file (after its first Write), against the
one-call-per-message rule; logged at once (A/clock.txt 23:22:04, A/failures.txt).
