# Blind derivation and classification at stage 7 of the blank history (milestone m6-stage7-residual-components)

Written by the Claude Opus 5.5 subagent in Phase 0, BEFORE the sealed directory was listed, named in a command or
opened. Working note, not the report. Sources: the repository's definitions and the kernel-checked stage-0-5 results at
the baseline c0bfa7c5ecab80ef5fcd2dbebe4dc38cb487f946 (BlankEarlyStages.lean, Stage3Components.lean,
Stage3ResidualTarget.lean, BlankStage45.lean, Stage5ResidualTarget.lean), by hand, and the bounded scratch evaluation
A/own_eval.lean (round R1 13:23:56-13:24:01 GMT, exit 0, output A/own_eval.out, 116 lines, 17 #eval E1-E17).
Notation: sigma_k := lapIter k blank, V_k := visitedIter k blank emptyVisited, T_k := tiling sigma_k, K(p) := the
half-edges q with T7.CurveConnected p q, Gamma_k := the curve component of axisEdge = <(0,0), south> in T_k. Cells (x, y);
neighbour north = (x, y + 1), east = (x + 1, y). core := blankCore = (0,0), (-1,0), (-1,-1), (0,-1); ring := blankRing =
(1,0), (1,1), (0,1), (-1,1), (-2,1), (-2,0), (-2,-1), (-2,-2), (-1,-2), (0,-2), (1,-2), (1,-1); block := core and ring
= [-2, 1] x [-2, 1] (sixteen cells; core and ring are disjoint, the reviewed closed fact used in `lapSymbols_blankStage3`).

What I knew before this note (disclosure): the brief's rules, its section 3 list of reviewed results (stages 0-5), its
section 4.1 outline (a)-(j); the commission (its verdict options A/B/C and its section 5 instruction: "the reviewed
allOddCornerFreeResidual_own_cell theorem shows that any target representative must have an odd cell off Γ₇. If every odd
cell lies on Γ₇, prove that and exclude the target immediately."); the record's header (the orchestrating session's
disclosure: it recalled the relation "stage-6 field = stage-5 field + the increments of the stage-5 visit counts", which
the reviewed theorems give as 2 on the core and 1 on the ring, without evaluating the increments); the previous report
and the previous blind classification (stages 3-5); the docstrings and statements of the reviewed modules (stages 0-5).
The brief does not name the new modules, the fixed statements, the expected verdict or any stage-6/7 fact. Nothing below
comes from the sealed directory (not listed, not named, not opened). No stage-6/7 fact below is inferred by analogy with
an earlier stage: each is derived from the definitions and the reviewed identities and checked by a bounded evaluation on
my explicit fields; where a stage-6/7 object coincides with an earlier one (the core loop), the coincidence is an
evaluated equality, stated as such. Nothing about stage 8 is formed: no lap is applied to the stage-7 field.

## (a) The exact target

`BlankResidualOccurrence 7 p` (Stage3ResidualTarget.lean:41) is `7 % 2 = 1 /\ AllOddCornerFreeResidual sigma_7 V_7 p`;
the first conjunct holds. `AllOddCornerFreeResidual sigma_7 V_7 p` (Stage3ResidualTarget.lean:33) is the conjunction:
- (a) `StageAnchorFree sigma_7 V_7 p` (ComponentToggle.lean:346): `forall (w : Cell) (s : Side), T7.CurveConnected p
  <w, s> -> V_7 w = true /\ not GammaCell sigma_7 w /\ not GammaCell (lapSymbols sigma_7) w /\
  not CompanionCell (lapSymbols sigma_7) w`. For every cell w carrying a half-edge of K(p):
  1. `V_7 w = true`: visited at stage 7 — a STAGE-7 statement;
  2. `not GammaCell sigma_7 w`: no side of w on Gamma_7, i.e. off Gamma_7 through EITHER arc (`GammaCell`,
     Companions.lean:38) — a STAGE-7 statement;
  3. `not GammaCell (lapSymbols sigma_7) w`: off Gamma_8, the origin curve of the field after lap 7 — refers to STAGE 8
     (lookahead);
  4. `not CompanionCell (lapSymbols sigma_7) w` (Companions.lean:41): off the companions attached by lap 8 (the lap of
     the stage-8 field; components of the stage-8 tiling) — refers to STAGE 8 (lookahead).
- (b) `not MeetsLine T7 p` (AxisIncidence.lean:48): no q in K(p) is `OnMirrorLine` ((midpoint q).2 = -1,
  AxisEdges.lean:56: the south side of a row-0 cell or the north side of a row-(-1) cell).
- (c) `forall q, T7.CurveConnected p q -> AboveLine q` (AxisEdges.lean:219: 0 <= q.cell.2).
- (d) `forall w s, T7.CurveConnected p <w, s> -> parity (sigma_7 w) = 1`.
- (e) `forall w s, T7.CurveConnected p <w, s> -> not IsCornerCell V_7 w` (CornerCells.lean:28: w in V_7 and the
  neighbours of w on two adjacent sides absent from V_7).
Stage-7 statements: the parity of the index, (a)1, (a)2, (b), (c), (d), (e). Referring to stage 8: (a)3 and (a)4 only.
p's own cell is always a cell of K(p): `T7.CurveConnected p <p.cell, p.side>` is `.refl p` (structure eta).

## (b) Lap 5 and the stage-6 field at every cell

sigma_5 = `blankStage5` (`lapIter_five_blank`, BlankStage45.lean:130): 2 on the core, 1 on the ring, 0 at every other
cell (BlankStage45.lean:39). Its complete lap (reviewed): `exists_lap_blankStage5` (BlankStage45.lean:56), length 20;
`itinerary_blankStage5_trace` (BlankStage45.lean:46): indices 0-20 are `blankStage2Trace ++ [axisEdge]`. Visit count of
EVERY cell in lap 5 (`visitCount_blankStage5`, BlankStage45.lean:74): 2 on the core, 1 on the ring, 0 elsewhere.

Stage 6: `lapIter_succ' 5 blank` (Returns.lean:112) gives sigma_6 = `lapSymbols sigma_5` = `lapSymbols blankStage5`, and
`lapSymbols sigma x = sigma x + increment (visitCount sigma x)` (Lap.lean:84). Closed `Fin 4` arithmetic, cell by cell:
- x in the core: (2 : Fin 4) + increment 2 = 0 (4 mod 4);
- x in the ring: (1 : Fin 4) + increment 1 = 2;
- every other cell: (0 : Fin 4) + increment 0 = 0.
So sigma_6 x = (if x in ring then 2 else 0): the value 2 on the twelve ring cells, the value 0 at every other cell (the
four core cells and every cell outside the block). Scratch E3: the counting-rule stand-in applied to `blankStage5`
(L = 20) equals this field on the box [-8, 7]^2 (its nonzero cells there: the 12 ring cells, value 2); outside the box
both vanish (sigma_5 vanishes off the block, and the cells of the lap-5 period are block cells, E2).

## (c) Stage 6: tiling, complete lap 6, visit counts; the stage-7 field at every cell

Tiling: `rotorOf` (Symbols.lean:34) is `right` on 2 and `left` on 0, so T6 has rotor `right` exactly on the ring and
`left` at every other cell (E4: exactly the 12 ring cells on the box; off the box sigma_6 = 0). The tile of a cell is
`Tile.ofRotor (oddColour x)` of its rotor (TruchetTiles.lean:40, 48). On the core the rotors are `left`, as in `blank`:
(0,0) even -> neSw, (-1,0) odd -> nwSe, (-1,-1) even -> neSw, (0,-1) odd -> nwSe.

Frozen itinerary (`itinerary`, Itinerary.lean:30) of sigma_6, by hand: <(0,0),S> -> exit W -> <(-1,0),E> -> exit S ->
<(-1,-1),N> -> exit E -> <(0,-1),W> -> exit N -> <(0,0),S> = axisEdge. Bounded first-return search over the indices
1..1000 returns 4 (E5); on the reviewed `itinerary`: 0 < 4, closure `itinerary sigma_6 4 = axisEdge`, no return at 1, 2, 3
(E6); indices 0-4 = `blankCoreTrace ++ [axisEdge]` (E6, an evaluated equality). So lap 6, the complete first directed
period (closure, first return = minimality), has length 4 (`exists_lap_of_first_return`, LapTrace.lean:37). Cell list of
one period: [(0,0), (-1,0), (-1,-1), (0,-1)]. Visit count of EVERY cell in lap 6 (`visitCount_eq_count_of_first_return`,
LapTrace.lean:42): 1 on each core cell, 0 at every other cell (E7; the ring is not passed).

Stage 7: `lapIter_succ' 6 blank` gives sigma_7 = `lapSymbols sigma_6`:
- x in the core: (0 : Fin 4) + increment 1 = 1;
- x in the ring: (2 : Fin 4) + increment 0 = 2;
- every other cell: (0 : Fin 4) + increment 0 = 0.
So sigma_7 x = (if x in core then 1 else if x in ring then 2 else 0): 1 on the four core cells, 2 on the twelve ring
cells, 0 at every cell outside the block. Scratch E8: the stand-in applied to my sigma_6 (L = 4) equals this field on the
box (its nonzero cells there: core 1, ring 2); outside the box both vanish (the lap-6 period's cells are core cells).

## (d) The visited sets V_6 and V_7

V_5 x = true iff x in core or x in ring (`visitedIter_five_blank`, BlankStage45.lean:151).
V_6 = `lapVisited (lapIter 5 blank) V_5` (`visitedIter_succ' 5`, Returns.lean:117), and `lapVisited sigma V x =
V x || decide (0 < visitCount sigma x)` (Lap.lean:88); with the lap-5 visit counts (2 on the core, 1 on the ring, 0
elsewhere): V_6 x = (core or ring) || (core or ring) = (core or ring).
V_7 = `lapVisited (lapIter 6 blank) V_6` (`visitedIter_succ' 6`); with the lap-6 visit counts (1 on the core, 0
elsewhere): V_7 x = (core or ring) || core = (core or ring).
So V_6 = V_7 = the sixteen cells of the block, exactly (E9: 16 cells each on the box, both equal to V_5 there; outside
the box V_5 is false and both counts vanish). Derived through the reviewed updates, not from the symbol support (which
is the ring alone at stage 6 and happens to be the block at stage 7).

## (e) Stage 7, FROZEN: tiling, the complete first directed period of Gamma_7, visit counts, cells of Gamma_7

Tiling: rotorOf 1 = rotorOf 0 = `left`, rotorOf 2 = `right`; so sigma_7 has rotor `left` on the core, `right` on the
ring, `left` at every other cell — cell by cell the rotor field of sigma_6 (a case split on core/ring membership); hence
T7 = T6 at every cell (E10 agrees on the box, tiles and rotors). No symbol update is formed: the stage-7 traversal below
is frozen geometry.

Frozen itinerary of sigma_7: bounded first-return search over the indices 1..1000 returns 4 (E11); on the reviewed
`itinerary`: 0 < 4, closure `itinerary sigma_7 4 = axisEdge`, no return at 1, 2, 3 (E12); indices 0-4 equal
`blankCoreTrace ++ [axisEdge]` (E12, an evaluated equality): 0 <(0,0),S>, 1 <(-1,0),E>, 2 <(-1,-1),N>, 3 <(0,-1),W>;
index 4 is <(0,0),S> = axisEdge. So the complete first directed period of Gamma_7 has length 4.

Visit count of EVERY cell in this frozen traversal (`visitCount_eq_count_of_first_return`, cell list of the period
[(0,0), (-1,0), (-1,-1), (0,-1)]): 1 on each core cell, 0 at every other cell (E13: 4 cells with a positive count on the
box, all core cells; E17: every cell of the period is a core cell, so the count vanishes off the box too).

Cells of Gamma_7 through either arc (`gammaCell_iff`, Companions.lean:43: GammaCell sigma x iff 0 < visitCount sigma x):
exactly the four core cells. Each core cell has exactly one arc on Gamma_7 (count 1), the arc of its listed entry side
(E16; entry side + its tile mate): (0,0) neSw {S,W}; (-1,0) nwSe {E,S}; (-1,-1) neSw {N,E}; (0,-1) nwSe {W,N}. The other
arc of each core cell — (0,0) {N,E}; (-1,0) {N,W}; (-1,-1) {S,W}; (0,-1) {E,S} (E16) — is off Gamma_7 and lies on some
other component of T7, but the CELL is a cell of Gamma_7: `GammaCell` is cellwise. No ring cell and no cell outside the
block is a cell of Gamma_7. Consistency check (not needed): the other Q-orbit of the origin component, of
`cross axisEdge` = <(0,-1), north> (the exit half-edges <(0,-1),N>, <(-1,-1),E>, <(-1,0),S>, <(0,0),W>), closes at Q^4,
passes the same four core cells, and none of its half-edges is an entry of the listed period (E15).

## (f) The stage-7 odd cells

parity (sigma_7 x) = 1 iff sigma_7 x is 1 or 3 iff x is a core cell (ring: parity 2 = 0; outside the block:
parity 0 = 0). The exact finite list: the four core cells (0,0), (-1,0), (-1,-1), (0,-1), symbol 1 each (E14 on the
box; outside the box sigma_7 = 0). EVERY one of them is a cell of Gamma_7 (visit count 1 in the frozen stage-7
traversal; E14, E17). No stage-7 odd cell lies off Gamma_7.

## (g) The commission's section 5: a simple complete exclusion

YES: all stage-7 odd cells lie on Gamma_7: forall w, parity (sigma_7 w) = 1 -> GammaCell sigma_7 w.
Exclusion, for EVERY half-edge p: if `AllOddCornerFreeResidual sigma_7 V_7 p`, then the reviewed
`allOddCornerFreeResidual_own_cell` (Stage5ResidualTarget.lean:68) — clause (d) at w = p.cell, s = p.side (p is
curve-connected to itself) and the SECOND conjunct of clause (a) at the same cell — gives parity (sigma_7 p.cell) = 1
and not GammaCell sigma_7 p.cell; the first makes p.cell a core cell, hence GammaCell sigma_7 p.cell; contradiction.
Hence not BlankResidualOccurrence 7 p for every p.
What it uses: the proved equality of lapIter 7 blank with the explicit field (two `lapSymbols` transitions through
`lapIter_succ'`: lap 5 from `lapIter_five_blank` and the reviewed `visitCount_blankStage5`; lap 6 from the complete lap
of sigma_6, closure at 4, first return and its cell list, through `visitCount_eq_count_of_first_return`); the complete
frozen stage-7 period (closure at 4, first return) and its cell list, giving the visit count of every cell; `gammaCell_iff`;
`allOddCornerFreeResidual_own_cell` (clause (d) and conjunct (a)2 at p's own cell only).
Why it covers EVERY half-edge: p's own cell is a cell of K(p) for every p (reflexivity), so no candidate population, no
component enumeration and no bound on where a component extends is needed; a component through the off-Gamma_7 arc of a
core cell still contains that core cell, which is a cell of Gamma_7 (cellwise exclusion, not component inequality).
Remark (not an exclusion): unlike stage 5, V_7 (the block) is NOT the set of Gamma_7 cells (the core): a ring cell is
visited and off Gamma_7, so conjuncts (a)1 and (a)2 alone do not clash at every p's own cell; the parity clause (d) is
needed. The geometric investigation stops here: no component of T7 is classified; clauses (b), (c), (e) are not
evaluated (not needed); the lookahead conjuncts (a)3 and (a)4 are not checked—not needed for exclusion.

## (h) Survivors

NONE. There is no candidate at all: the set of half-edges whose own cell is odd and off Gamma_7 is empty. No clause
remains; stage 8 is not needed and nothing about it was constructed, evaluated or reasoned about.

## (i) Expected verdict

B (no occurrence at stage 7): forall p, not BlankResidualOccurrence 7 p. Carried by: clause (d) (all-oddness) together
with the second conjunct of `StageAnchorFree` (off Gamma_7), both at p's own cell, because every stage-7 odd cell is a
cell of Gamma_7. Not used: (a)1 (V_7 is established as data, as the commission's section 4 asks), (b), (c), (e), and the
lookahead conjuncts (a)3, (a)4. A possible symbolic combination with the reviewed `blankResidualOccurrence_lower_bound`
(Stage5ResidualTarget.lean:87, 7 <= r): an occurrence at a return r has 9 <= r (r odd, 7 <= r and r /= 7); this
concerns the returns 1, 3, 5, 7 only, excludes nothing at any later return and authorises no evaluation of stage 9.

## (j) Scratch evaluations (A/own_eval.lean; one round, R1, exit 0; output A/own_eval.out, 116 lines, 0 diagnostics)

Every #eval evaluates only: `itinerary` and the map Q of `tiling` at the explicit fields `blankStage5` (the reviewed
stage-5 field), own6 (= the stage-6 field of (b)) and own7 (= the stage-7 field of (c)); my stand-in `ownLapByCount`
(one lap by the counting rule: sigma x + increment (occurrences of x in the cell list of one period)) applied to
`blankStage5` and own6 ONLY, never to own7; my explicit visited-set formulas ownV5, ownV6, ownV7; the explicit lists
`blankCore`, `blankRing`, `blankCoreTrace`, `blankStage2Trace` (reviewed lists; the last two are reviewed traces of
lower stages, used for comparison) and my list ownSides; `tiling`, `rotorOf`, `parity`, `cross`, `Tile.mate` on explicit
cells and sides. Stage range: stages <= 7 (the objects of stages 5, 6 and 7, and the reviewed lower-stage traces used for
comparison). Bounds: first-return searches over the indices 1..1000; listings of one period and its closing index (21
indices for the reviewed stage-5 field, 5 for own6 and own7); Q-orbits of 4 or 5 entries; field and set comparisons on
the box [-8, 7]^2 (256 cells).
- E1: first return of `blankStage5` in 1..1000 -> some 20 (sanity; reviewed length 20).
- E2: on the reviewed itinerary of `blankStage5`, L = 20: (0 < 20, closure, no earlier return) = (true, true, true);
  indices 0-20 equal `blankStage2Trace ++ [axisEdge]` -> true; nonzero counts on the box: 2 at the four core cells,
  1 at the twelve ring cells (16 cells).
- E3: stand-in applied to `blankStage5` with L = 20 equals own6 on the box -> true; own6's nonzero cells there: the 12
  ring cells, value 2.
- E4: rotor of own6 is `right` iff the cell is a ring cell, on the box -> true; those cells: the 12 ring cells.
- E5: first return of own6 in 1..1000 -> some 4.
- E6: on the reviewed itinerary of own6, L = 4: (true, true, true); indices 0-4 listed; equal to
  `blankCoreTrace ++ [axisEdge]` -> true.
- E7: counts of the frozen stage-6 period on the box: 1 at the four core cells, nothing else; the period's cell list
  [(0,0), (-1,0), (-1,-1), (0,-1)].
- E8: stand-in applied to own6 with L = 4 equals own7 on the box -> true; own7's nonzero cells: core 1, ring 2.
- E9: my V6 and V7 (L6 = 4) on the box: 16 and 16 cells, both equal to V5 on the box -> (16, 16, true, true, the
  block's 16 cells).
- E10: `tiling own7 c = tiling own6 c` and `rotorOf (own7 c) = rotorOf (own6 c)` on the box -> (true, true).
- E11: first return of own7 in 1..1000 -> some 4.
- E12: on the reviewed itinerary of own7, L = 4: (true, true, true); indices 0-4 listed; equal to
  `blankCoreTrace ++ [axisEdge]` -> true.
- E13: counts of the frozen stage-7 period on the box: 1 at the four core cells; 4 cells; the period's cell list
  [(0,0), (-1,0), (-1,-1), (0,-1)].
- E14: odd cells of own7 on the box: exactly the 4 core cells, symbol 1, count 1 each.
- E15: the Q-orbit of `cross axisEdge` in `tiling own7`: Q^4 returns to it -> true; it occurs twice among the first 5
  iterates (indices 0 and 4); its 4 entries listed; its distinct cells are the 4 core cells, all with a positive count;
  disjoint from the entry period -> true.
- E16: per core cell: its stage-7 tile, its entry half-edge in the stage-7 period with the tile mate, and the two other
  sides; listed in (e).
- E17: every odd cell of own7 on the box has a positive count -> true; 4 odd cells; every cell of the stage-7 period is
  a core cell -> true.
Not evaluated: `lapIter`, `visitedIter`, `visitCount`, `lapSymbols`, `lapVisited` (noncomputable), any term of the walker,
any symbol update of the stage-7 field, any update of a visited set by the stage-7 traversal, any lookahead conjunct,
anything about stage 8. Failures or reruns in Phase 0: no command failed; one correction of my own log text, F1 in
A/failures.txt (one of the six words, inside a file name in a clock entry), found by a word scan after this note was
first written and corrected in place before this note was hashed.
