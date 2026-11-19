# Gate record of the agent (Opus 5.5), milestone m6-stage13-residual-components, Phase 0

Clock reading (fresh `date -u`, taken in the command that wrote this file): Thu Nov 19 20:17:04 UTC 2026

gate opened

The gate procedure (G1)-(G4) of the brief, section 0, for the agent's own derivation:

(G1) Candidate. My stage-13 evaluation (A/own_eval.lean, round R1 20:11:25-20:11:33 GMT, output A/own_eval.out, E17-E21)
names exactly one component of the frozen stage-13 tiling among the 96 candidate half-edges whose six stage-13 conditions
all hold: the loop of the four cells (-1, 1), (0, 1), (0, 2), (-1, 2) around the lattice vertex (-1/2, 3/2), carrying the
eight candidate half-edges <(-1,1),N>, <(-1,1),E>, <(0,1),N>, <(0,1),W>, <(-1,2),S>, <(-1,2),E>, <(0,2),S>, <(0,2),W>.
The explicit candidate of the gate: gateCand = <(-1, 1), north> (an entry half-edge: (-1, 1) has even colour).

(G2) Justification (kernel-checked). File A/gate_proof.lean: sha256 eb4b982a72a46e054e78438acc4caa1c9294fc2d347f313db640a1bddcd3a65a, 270 lines; compiled from the
repository by `lake env lean` (round R2, 20:15:39-20:15:42 GMT), exit status 0, its only output the #print line:
  'TurmiteLean.Parity.gate_stage13_candidate' depends on axioms: [propext, choice, Quot.sound]
(printed inside `namespace TurmiteLean.Parity` with `open Classical`; the same #print with the full name outside the
namespace, in the probe copy A/gate_proof_fullname_probe.lean, round R4 20:16:38-20:16:39 GMT, exit 0, prints:
  'TurmiteLean.Parity.gate_stage13_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] )
Tail probe (round R3, 20:16:04-20:16:06 GMT, a copy with a false example before `end`): exactly one error, at the probe
line, so the whole file was processed; its #check printed the statement below.
Contents of the proof: gateStage12 / gateStage13 proved equal to `lapIter 12 blank` / `lapIter 13 blank` (gate_lapIter_twelve,
gate_lapIter_thirteen) from the reviewed `lapIter_eleven_blank` and `visitCount_blankStage11` through `lapIter_succ'`
(lapSymbols applied to blankStage11 and gateStage12 only); for lap 12 and for the FROZEN stage-13 traversal the closure at 4,
the first return (no return at 0 < m < 4), the complete first period (`exists_lap_of_first_return`: gate_lap12, gate_lap13)
and the visit count of EVERY cell (`visitCount_eq_count_of_first_return`: gate_visitCount12, gate_visitCount13 = the count in
blankCore); V12 and V13 through `visitedIter_succ'` from `visitedIter_eleven_blank` (gate_visitedIter_twelve,
gate_visitedIter_thirteen: both the core, the ring and the cells of lap 10, i.e. the 34 cells of [-3, 2]^2 without (2, 0) and
(2, -1)); the COMPLETE component of gateCand in `tiling gateStage13` (gate_component_iff: exactly the eight half-edges of
gateComponent, both directed orbits, each closed by the explicit period 4: gate_power_four, gate_power_four_cross, through
`connected_iff_two_orbits`, `orbit_iff_period_representatives`, `connected_power`, `connected_trans`).

The gate theorem (name and statement, as in the source):
theorem gate_stage13_candidate :
    (∀ (w : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected gateCand ⟨w, s⟩ →
      visitedIter 13 blank emptyVisited w = true ∧ ¬ GammaCell (lapIter 13 blank) w) ∧
    ¬ MeetsLine (tiling (lapIter 13 blank)) gateCand ∧
    (∀ q : LatticeHalfEdge, (tiling (lapIter 13 blank)).CurveConnected gateCand q → AboveLine q) ∧
    (∀ (w : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected gateCand ⟨w, s⟩ →
      parity (lapIter 13 blank w) = 1) ∧
    (∀ (w : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected gateCand ⟨w, s⟩ →
      ¬ IsCornerCell (visitedIter 13 blank emptyVisited) w)

Its five conjuncts are the six current-stage conditions of the commission for the component of gateCand: (1) every cell
visited at stage 13 and (2) not a cell of Gamma_13 (the first two conjuncts of `StageAnchorFree`); (3) the component avoids the
mirror line; (4) every half-edge above the line; (5) every cell odd; (6) no cell a corner of the actual V13. The two lookahead
conjuncts of `StageAnchorFree` are not stated, evaluated or used in A/gate_proof.lean.

(G3) This record and one entry in A/clock.txt are written BEFORE any command, file or reasoning of mine concerning lap 13 or
stage 14; next, `chmod a-w` on A/gate_proof.lean and on this file.

(G4) Only after this record exists does anything of mine concern lap 13 or stage 14, and then only to decide the two remaining
lookahead conditions (no cell of the original stage-13 component on Gamma_14; none a stage-14 companion cell).
