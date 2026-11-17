# Own blind reconstruction of stages 0-3 of the blank history (agent's working note)

Written by the Claude Opus 5.5 subagent BEFORE the sealed directory was listed, named or opened. A working
note, not the report. Sources: the repository's definitions (read with the Read tool, cited below) and the
agent's scratch evaluation `A/own_eval.lean` (two rounds, item (g)).

Disclosure of prior knowledge. The brief, read before this note, discloses features of the fixed
statements: the witness cell (-1, 1) ([S28], [S26]; negative controls N1, N9); the doubly passed cell
(-1, 0) (N1, N9); the lap lengths 4, 4, 20, 4 of [S8]-[S11] (brief step 6(c)); the return time 28 of [S33]
(N7); the names `blankCore`, `blankRing`, `blankStage2`, `blankStage3`; that [S31] says the stage-3
witnesses are the twelve cells of `blankRing`; that [S32] says there is no witness at stages 0, 1, 2. None of
these was used as an input below; every value was derived from the definitions by hand and then checked by
the scratch evaluation; but this note is blind only to the TEXTS of the sealed statements, not to these
features.

## (a) Conventions verified in the sources

1. `Cell` is `Int × Int` (Lattice.lean:4). `neighbour` (Lattice.lean:19): north (x, y+1), east (x+1, y),
   south (x, y-1), west (x-1, y): x grows eastwards, y northwards. Cell (x, y) is the unit square centred
   at (x, y): `midpoint` (Lattice.lean:37) of ⟨c, north⟩ is (2x, 2y+1) in doubled coordinates.
2. `cross ⟨c, s⟩ = ⟨neighbour c s, s.opposite⟩` (Lattice.lean:22).
3. `oddColour c = decide ((c.1 + c.2) % 2 = 1)` (TruchetTiles.lean:48) with `Int` emod: (-1, 0), (0, -1),
   (-2, 1), (-2, -1), (1, -2), (-1, -2) ... are odd; (0, 0), (-1, -1), (-1, 1), (-2, 0), (-2, -2) are even.
4. Entry sides: `TruchetOrientation.isEntry` (TruchetOrientation.lean:7) and `entryPair` (Symbols.lean:84):
   north and south at an even cell, east and west at an odd cell (`entryPair false = (north, south)`,
   `entryPair true = (east, west)`).
5. Tiles (`Tile.mate`, TruchetTiles.lean:15): `neSw` pairs N-E and S-W; `nwSe` pairs N-W and S-E.
   `Tile.ofRotor` (TruchetTiles.lean:40): rotor `left` gives `nwSe` at an odd cell and `neSw` at an even cell;
   rotor `right` gives `neSw` at an odd cell and `nwSe` at an even cell. `rotorOf` (Symbols.lean:34): `left`
   on 0, 1 and `right` on 2, 3. `tiling σ c = Tile.ofRotor (oddColour c) (rotorOf (σ c))` (Symbols.lean:37,
   `tiling_apply` :39). `rotorConfiguration` (TruchetTiles.lean:50).
6. The itinerary (Itinerary.lean:30, `itinerary_succ` :35): `itinerary σ 0 = axisEdge = ⟨(0, 0), south⟩`
   (Certificate.lean:30) and `itinerary σ (n + 1) = cross ((tiling σ).internal (itinerary σ n))`: FIRST the
   tile pairing `internal` (`Configuration.internal`, TilingConnectivity.lean:5: ⟨c, (T c).mate s⟩), THEN
   `cross`. Consistent with `curveGraph = ⟨externalMatching, internalMatching⟩` (TilingConnectivity.lean:16)
   and `Q p = segment.mate (repairing.mate p)` (OrbitCorrespondence.lean:7). The itinerary lists entry
   half-edges only (`itinerary_entry`).
7. `lapIter` (Transport.lean:57): `lapIter 0 σ = σ`, `lapIter (k + 1) σ = lapIter k (lapSymbols σ)`;
   `lapIter_succ'` (Returns.lean:112): `lapIter (k + 1) σ = lapSymbols (lapIter k σ)`. Hence index k of
   `lapIter k blank` is the field after k laps: σ_0 = blank, σ_(k+1) = lapSymbols σ_k. `visitedIter`
   (Transport.lean:61, `visitedIter_succ'` Returns.lean:117) likewise with `lapVisited` (Lap.lean:88).
8. `lapSymbols σ x = σ x + increment (visitCount σ x)` (Lap.lean:84), `increment n = n mod 4`
   (Symbols.lean:43). `visitCount σ x` counts the two entry half-edges of x lying on Γ(σ) (Lap.lean:70).
   For a COMPLETE lap, `Lap.occurrences_eq_visitCount` (Itinerary.lean:247) equates it with the number of
   k < length with `(itinerary σ k).cell = x`.
9. `Lap` (Itinerary.lean:65): `length`, `positive`, `period : itinerary σ length = axisEdge`, `minimal`.
10. `GammaCell σ x = ∃ s, OnGamma σ ⟨x, s⟩` (Companions.lean:38); `gammaCell_iff` (Companions.lean:43):
    `GammaCell σ x ↔ 0 < visitCount σ x`; `visitCount_zero_iff` (Lap.lean:183):
    `visitCount σ x = 0 ↔ ∀ s, ¬ OnGamma σ ⟨x, s⟩`.

Lattice vertex used below: v = (-1/2, -1/2), the common corner of the cells (0, 0) (north-east of v),
(-1, 0) (north-west of v), (-1, -1) (south-west of v) and (0, -1) (south-east of v); v is the west end of
the axis edge, whose midpoint is (0, -1/2). I call these four cells the CORE and write
RING for the twelve cells (1, 0), (1, 1), (0, 1), (-1, 1), (-2, 1), (-2, 0), (-2, -1), (-2, -2), (-1, -2),
(0, -2), (1, -2), (1, -1) (the 4 x 4 block [-2, 1] x [-2, 1] minus the core).

## (b) Stages 0, 1, 2: tiling, complete directed lap, closure, first return, visit counts

Stage 0. σ_0 = `blank` = 0 everywhere; every rotor `left`; `tiling σ_0` is `allLeft` (FiniteSupport.lean:41):
`neSw` at even cells, `nwSe` at odd cells.
Lap: ι_0 = ⟨(0,0), S⟩ (neSw: exit W) ; ι_1 = ⟨(-1,0), E⟩ (odd, nwSe: exit S) ; ι_2 = ⟨(-1,-1), N⟩ (even,
neSw: exit E) ; ι_3 = ⟨(0,-1), W⟩ (odd, nwSe: exit N) ; ι_4 = ⟨(0,0), S⟩ = axisEdge. L_0 = 4. First return:
ι_1, ι_2, ι_3 lie at other cells, so none is the axis edge. Visit counts: 1 at each core cell, 0 at every
other cell. (This is the four-arc loop of `allLeft_power_four`, FiniteSupport.lean:66, around v.)

Stage 1. σ_1 = 1 on the core, 0 elsewhere. The symbol 1 has rotor `left`, so `tiling σ_1 = tiling σ_0`
(= `allLeft`) and the lap is the same: ι_0..ι_3 as at stage 0, ι_4 = axisEdge, L_1 = 4, first return at 4;
visit counts 1 on the core, 0 elsewhere.

Stage 2. σ_2 = 2 on the core, 0 elsewhere: the core cells have rotor `right`, every other cell `left`. Tiles
at the core: (0,0) even/right -> nwSe; (-1,0) odd/right -> neSw; (-1,-1) even/right -> nwSe; (0,-1)
odd/right -> neSw; elsewhere the `allLeft` tile.
Lap (entry half-edge, then the exit side given by the tile):
ι_0 ⟨(0,0),S⟩ E; ι_1 ⟨(1,0),W⟩ N; ι_2 ⟨(1,1),S⟩ W; ι_3 ⟨(0,1),E⟩ S; ι_4 ⟨(0,0),N⟩ W; ι_5 ⟨(-1,0),E⟩ N;
ι_6 ⟨(-1,1),S⟩ W; ι_7 ⟨(-2,1),E⟩ S; ι_8 ⟨(-2,0),N⟩ E; ι_9 ⟨(-1,0),W⟩ S; ι_10 ⟨(-1,-1),N⟩ W;
ι_11 ⟨(-2,-1),E⟩ S; ι_12 ⟨(-2,-2),N⟩ E; ι_13 ⟨(-1,-2),W⟩ N; ι_14 ⟨(-1,-1),S⟩ E; ι_15 ⟨(0,-1),W⟩ S;
ι_16 ⟨(0,-2),N⟩ E; ι_17 ⟨(1,-2),W⟩ N; ι_18 ⟨(1,-1),S⟩ W; ι_19 ⟨(0,-1),E⟩ N; ι_20 = ⟨(0,0),S⟩ = axisEdge.
L_2 = 20. First return: for 0 < m < 20, ι_m is not ⟨(0,0), S⟩ (the only other occurrence of (0,0) is
ι_4 = ⟨(0,0), N⟩). Visit counts: 2 at each core cell — (0,0) at ι_0, ι_4; (-1,0) at ι_5, ι_9; (-1,-1) at
ι_10, ι_14; (0,-1) at ι_15, ι_19 — 1 at each of the twelve ring cells, 0 elsewhere (4·2 + 12·1 = 20).

## (c) The fields σ_1, σ_2, σ_3 and the visited sets

- σ_1: 1 on the four core cells, 0 elsewhere.
- σ_2: 2 on the four core cells, 0 elsewhere.
- σ_3 = σ_2 + increment(count at stage 2): core 2 + 2 = 4 ≡ 0; ring 0 + 1 = 1; elsewhere 0. So σ_3 is 1 on
  the twelve ring cells and 0 elsewhere (the core returns to 0).
- V_0 = `emptyVisited`; V_1 = the core; V_2 = V_1 ∪ (cells of Γ_1) = the core; (for completeness, allowed up
  to V_3) V_3 = V_2 ∪ (cells of Γ_2) = core ∪ ring, 16 cells.

## (d) The stage-3 tiling and its origin curve

σ_3 takes only the values 0 and 1, so every rotor is `left` and `tiling σ_3 = allLeft`, the tiling of stages
0 and 1. The stage-3 origin curve Γ_3 is the four-arc loop around v: lap ι_0..ι_3 as at stage 0, closure
ι_4 = axisEdge, first return at 4, L_3 = 4. Its cells are the four core cells, each visited once (count 1);
every other cell has stage-3 visit count 0. (Only the frozen stage-3 traversal is used; the lap of σ_3 is
never applied to produce a further field.)

## (e) Odd cells at stage 3; the witness I offer

The cells with odd σ_3 are exactly the twelve ring cells (symbol 1). None lies on Γ_3: each has stage-3
count 0. The witness I would offer: w = (-1, 1) — the first of the three cells that lap 2 traverses between
its two passes of the north-west core cell (-1, 0) (ι_6). σ_3(-1, 1) = 1, parity 1. Every side of w is off
Γ_3: the stage-3 lap is a complete first period (closure at 4, no earlier return) not containing (-1, 1), so
`visitCount σ_3 (-1,1) = 0` by `Lap.occurrences_eq_visitCount`, and `visitCount_zero_iff` gives
∀ s, ¬ OnGamma σ_3 ⟨(-1,1), s⟩ — both arcs ({N, E} and {S, W} of its `neSw` tile) are off the origin
component; then `gammaCell_iff` gives ¬ GammaCell σ_3 (-1, 1). Any of the twelve ring cells would serve.

Earlier stages: stage 0 has no odd cell; stage 1's odd cells are the four core cells, each on Γ_1 (count 1);
stage 2 has no odd cell (symbols 0 and 2). So within stages 0-3, stage 3 is the first stage with a witness.

The doubly passed cell (-1, 0) is NOT a witness: σ_3(-1, 0) = 0 (even) and it lies on Γ_3 (count 1).

## (f) Verdict on each clause of the description

The description is quoted at commission line 53 = record line 59 (the brief's "record lines 61-63" is a
citation slip: those lines hold "Check each part independently ..." and "The earlier mental calculation is
not evidence ...").

1. "At stage 2 there are four right-rotor cells around the origin vertex." CONFIRMED, reading "the origin
   vertex" as v = (-1/2, -1/2) (the west end of the axis edge; the vertex around which the stage-0 and
   stage-1 origin loops turn). The right-rotor cells of σ_2 are exactly the four core cells — no other cell
   has rotor `right`. (Under the other end of the axis edge, (1/2, -1/2), the clause would be false: the
   right-rotor cells are not around it.)
2. "Lap 2 passes the north-west one twice" CONFIRMED with an addition: the north-west core cell is (-1, 0)
   (visits ι_5 = ⟨(-1,0), E⟩ and ι_9 = ⟨(-1,0), W⟩, count 2). But it is not singled out: lap 2 passes EACH
   of the four core cells twice.
3. "traversing three unvisited cells between those passes" CONFIRMED: between ι_5 and ι_9 the lap visits
   ι_6 (-1, 1), ι_7 (-2, 1), ι_8 (-2, 0) — three cells, none in V_2 (= the core). The same holds around each
   core cell (three cells of the ring between its two passes).
4. "This produces a detaching graze" CONFIRMED at m = 2 in the half-edge form (DG) of the earlier report:
   w = (-1, 1), s = south: visitCount σ_2 w = 1, parity (σ_2 w) = 0, OnGamma σ_2 ⟨w, S⟩ (ι_6) and
   ¬ OnGamma σ_3 ⟨w, S⟩ (stage-3 count 0). Every ring cell is such a graze.
5. "and an odd cell off the origin curve at stage 3." CONFIRMED: w = (-1, 1), σ_3 w = 1, ¬ GammaCell σ_3 w.
   The doubly passed cell (-1, 0) and the grazed witness (-1, 1) are different cells; the doubly passed
   cell is even at stage 3 and on Γ_3.

Indexing: "stage 2" = σ_2 = `lapIter 2 blank`; "lap 2" = the lap of σ_2 (whose transition gives σ_3);
"stage 3" = σ_3 = `lapIter 3 blank`. Orientation: x east, y north as in `neighbour`.

## (g) Scratch evaluations run

All with `cd /Users/liamwelsh/Claude/turmite-lean && lake env lean <A>/own_eval.lean`, on the agent's own
explicit fields f0 (0), f1 (1 on core), f2 (2 on core), f3 (1 on ring) — defined in the scratch file, not the
sealed definitions — and only stage <= 3 objects; no walker term; the lap of f3 never applied.

- Round 1, 20:02:05, exit 1 (failure F1): the helper `box` was ill-typed; E1, E2, E3, E5 printed, E4, E6, E7,
  E8 aborted. Copies: `A/own_eval_r1.lean`, `A/own_eval_r1.out`.
- Round 2, 20:02:43, exit 0, no diagnostic (`A/own_eval.lean` sha256 ff8848928c7f6791..., output
  `A/own_eval.out` sha256 a20dae377253e60a...):
  E1 first returns below 60: (some 4, some 4, some 20, some 4);
  E2 the itineraries of f0, f1, f3 (indices 0-4) and f2 (indices 0-20): exactly the lists of (b) and (d);
  E3 tiles at (0,0), (-1,0), (-1,-1), (0,-1), (-1,1) at stages 0..3: core neSw/nwSe/neSw/nwSe at stages
     0, 1, 3 and nwSe/neSw/nwSe/neSw at stage 2; (-1,1) neSw throughout;
  E4 stage-2 counts on the 9 x 9 box [-4, 4]^2: the four core cells 2, the twelve ring cells 1, no other cell;
  E5 the period cells of f0, f1, f3: the core, in the order (0,0), (-1,0), (-1,-1), (0,-1);
  E6 the transitions f(k+1) x = f(k) x + increment(count) on the box for laps 0, 1, 2: true, true, true;
  E7 every rotor of f3 on the box is `left`; the odd cells of f3 on the box are the twelve ring cells, each
     with stage-3 count 0;
  E8 odd cells on the box: f0 none; f1 the four core cells, each with count 1; f2 none.
The box evaluations are a guide only (they cover finitely many cells); the kernel-checked theorems must cover
every cell.
