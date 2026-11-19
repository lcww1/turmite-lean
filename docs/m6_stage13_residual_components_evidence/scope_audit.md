# Scope audit — m6-stage13-residual-components (evidence file of the agent, Claude Opus 5.5; not the report)

Composed by make_scope_audit.py from evaluation_sites.txt (Section 5, inserted verbatim), the mechanical name
listings of my scratch Lean files (Section 8), the control classification (Section 10), the elaboration
diagnostics of the 44 placed theorems (elaboration_diagnostics.txt; Sections 6 and 7; correction round A2) and my
logs (clock.txt, rounds.txt, failures_and_reruns.txt). Times are GMT, 2026-11-19, from `date -u` readings or file
times.

## 1. Which stages were constructed

- Stages 12 and 13 (laps 11 and 12; the commission permits them unconditionally): [D3] `blankStage12`, [D4]
  `blankStage13` in BlankStage1213.lean; proved equal to `lapIter 12 blank` and `lapIter 13 blank` by [S2] and [S7]
  from [S1] and [S6] (lap 11 from the reviewed counts `visitCount_blankStage11`; lap 12 from [S5]). The visited
  sets V12 and V13 by [S11] and [S12], through `visitedIter_succ'` from the reviewed `visitedIter_eleven_blank`.
- Stage 14 (lap 13), AFTER both gates and solely for the two lookahead conjuncts: [D8] `blankStage14` in
  Stage13Lookahead.lean, proved equal to `lapIter 14 blank` by [S30] from [S29] (lap 13 from [S10]).
- Not constructed: any field, itinerary, visit count or visited set after lap 14; any lap of the stage-14 field; the
  visited set at stage 14. No file of mine that is compiled names a stage numeral >= 15 after `lapIter`,
  `visitedIter` or `BlankResidualOccurrence` (scope scan (b), (f); the name listings of Section 8); the
  scope-control TEXT copies NC1 and NC6 name 15 by design and were never compiled (Section 9).

## 2. Which frozen curves were inspected

- Gamma_12, FROZEN (the traversal of the stage-12 field from which lap 12 reads its counts): period 4, the reviewed `blankCoreTrace`
  ([S3], [S4]); visit counts of every cell ([S5]).
- Gamma_13, FROZEN: period 4, again `blankCoreTrace` ([S8], [S9]); visit counts of every cell ([S10]); its cells,
  the core ([S14]). No symbol of the stage-13 field is updated in Stage13ResidualTarget.lean.
- Components of the frozen stage-13 tiling: the complete component of the candidate, both directed orbits with period
  4 ([S17]); for every half-edge, the four entries of `stage13Nearby` ([S26]); the closed case split over every side
  of every cell of `blankOne12` ([S27]).
- Gamma_14, FROZEN: period 4, the reviewed `blankEastTrace` ([S31], [S32]); visit counts of every cell ([S33]); its
  cells, `blankEast` ([S34]). No other component of the stage-14 tiling was inspected: there is no attachment site
  ([S35]), hence no companion component.
- In scratch (Phase 0; own_classification.md (j)): the frozen itineraries of the reviewed stage-11 field and of my
  stage-12, stage-13 and stage-14 fields; in the frozen stage-13 tiling the Q-orbits of the 96 candidate half-edges,
  of their crossing partners and of two half-edges at the right cells; the other Q-orbit of each origin component.

## 3. Whether the stage-14 gate opened

- My gate: OPENED. Recorded in A/gate_record.md by the command whose clock reading is 20:17:04 (made read-only with
  the proof at 20:17:21), on the kernel-checked scratch theorem `gate_stage13_candidate` (A/gate_proof.lean, sha256
  eb4b982a72a46e054e78438acc4caa1c9294fc2d347f313db640a1bddcd3a65a, round R2 20:15:39-20:15:42, exit 0, footprint
  propext, Classical.choice, Quot.sound), candidate <(-1, 1), north>.
- The order of my work: no command and no file of mine concerned lap 13 or stage 14 before my gate record; one
  thought did (S1 in failures_and_reruns.txt: the phrase "the core cells will get +1 at lap 13", formed between the
  Read of CornerCells.lean and the 20:04:21 command), stopped at once; it was logged late (20:18:46). (My gate
  record and my 20:17:04 clock entry say that nothing of mine, reasoning included, concerned lap 13 before the
  record; S1 is such a thought, so that sentence of theirs is inexact; both stay as written.) Apart from S1, my
  reasoning about lap 13 began after the 20:17:21 reading (my log); my first FILE concerning stage 14 is
  own_eval14.lean (file time
  20:19:37) and my first COMMAND its text scan at 20:19:49.
- The orchestrating session's gate: as the sealed note states, recorded in its clock log at 19:14:01 GMT.
- In the modules: the gate theorem is [S24] `stage13_candidate_current_stage_conditions`
  (Stage13ResidualTarget.lean:200); lap 13 is applied in Stage13Lookahead.lean only ([S29], [S30]).

## 4. What the established verifier re-checked

- The prescribed verifier run (21:15:17-21:18:08, one invocation): `lake build`, `lake build TurmiteLean.Parity.All`,
  `lake env lean` of each of the 230 TurmiteLean/Parity/*.lean modules, the statement generator (it reads every
  Parity module but All.lean), the statement listing and the kernel audit of every `TurmiteLean.Parity` constant, the
  proof-source scan of 232 Lean files, the preserved-milestone check. It re-checks the existing modules; what the
  existing modules evaluate was not inspected.
- The root `verify.sh` replica (21:23:40-21:24:26): the root library and its 33 modules, its statement listing,
  kernel audit and scans, on a copy of the repository.
- The dry run of the statement listing and kernel audit (21:05:49-21:06:13): my scratch copy of the generator read
  every TurmiteLean/Parity/*.lean of the repository except All.lean, and the kernel audit was elaborated over every
  `TurmiteLean.Parity` constant.
- These three runs re-check or list every existing module; what the existing modules evaluate was not inspected for
  this audit.

## 5. Evaluation sites of the new modules (evaluation_sites.txt, inserted verbatim)

```
Evaluation-site listing of the m6-stage13-residual-components modules (by evaluation_sites.py, python3 -I;
reads the placed modules TurmiteLean/Parity/BlankStage1213.lean, Stage13ResidualTarget.lean and
Stage13Lookahead.lean only).

PART 1: every code line (outside comments and docstrings) containing decide, rfl, show, unfold, simp, set_option or subst.
  BlankStage1213.lean:57 [lapSymbols_blankStage11] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show blankStage11 x + increment (visitCount blankStage11 x) = blankStage12 x
  BlankStage1213.lean:69 [lapSymbols_blankStage11] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show (if x ∈ blankThree11 then (3 : Symbol) else if x ∈ blankTwo11 then 2 else if x ∈ blankOne11 then 1 else 0
  BlankStage1213.lean:111 [lapSymbols_blankStage12] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show blankStage12 x + increment (visitCount blankStage12 x) = blankStage13 x
  BlankStage1213.lean:113 [lapSymbols_blankStage12] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show (if x ∈ blankTwo12 then (2 : Symbol) else if x ∈ blankOne12 then 1 else 0) +
  BlankStage1213.lean:155 [visitedIter_twelve_blank] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show (visitedIter 11 blank emptyVisited x || decide (0 < visitCount (lapIter 11 blank) x)) = true ↔
  BlankStage1213.lean:175 [visitedIter_thirteen_blank] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show (visitedIter 12 blank emptyVisited x || decide (0 < visitCount (lapIter 12 blank) x)) = true ↔
  BlankStage1213.lean:60 [lapSymbols_blankStage11] decide #1: ∀ y, y ∈ blankStage11Trace.map HalfEdge.cell → blankStage11 y + increment ((blankStage11Trace.map HalfEdge.cell).count y) = blankStage12 y (closed over the cell list of the reviewed stage-11 period)
  BlankStage1213.lean:63 [lapSymbols_blankStage11] decide #2: ∀ y, y ∈ blankThree11 → y ∈ blankStage11Trace.map HalfEdge.cell (closed inclusion)
  BlankStage1213.lean:65 [lapSymbols_blankStage11] decide #3: ∀ y, y ∈ blankTwo11 → y ∈ blankStage11Trace.map HalfEdge.cell (closed inclusion)
  BlankStage1213.lean:67 [lapSymbols_blankStage11] decide #4: ∀ y, y ∈ blankTwo12 → y ∈ blankStage11Trace.map HalfEdge.cell (closed inclusion)
  BlankStage1213.lean:74 [lapSymbols_blankStage11] decide #5: ∀ y, y ∈ blankOne11 → y ∈ blankStage11Trace.map HalfEdge.cell ∨ y ∈ blankOne12 (closed)
  BlankStage1213.lean:77 [lapSymbols_blankStage11] decide #6: (1 : Symbol) + increment 0 = 1 (a cell of blankOne11 off the period)
  BlankStage1213.lean:79 [lapSymbols_blankStage11] decide #7: ∀ y, y ∈ blankOne12 → y ∈ blankStage11Trace.map HalfEdge.cell ∨ y ∈ blankOne11 (closed)
  BlankStage1213.lean:82 [lapSymbols_blankStage11] decide #8: (0 : Symbol) + increment 0 = 0 (any other cell off the period)
  BlankStage1213.lean:89 [itinerary_blankStage12_trace] decide #1: the whole statement: indices 0-4 of the frozen itinerary of blankStage12 equal blankCoreTrace ++ [axisEdge]
  BlankStage1213.lean:93 [exists_lap_blankStage12] decide #1: 0 < 4
  BlankStage1213.lean:93 [exists_lap_blankStage12] decide #2: itinerary blankStage12 4 = axisEdge (closure)
  BlankStage1213.lean:93 [exists_lap_blankStage12] decide #3: ∀ m, m < 4 → 0 < m → itinerary blankStage12 m ≠ axisEdge (first return)
  BlankStage1213.lean:100 [visitCount_blankStage12] decide #1: 0 < 4
  BlankStage1213.lean:100 [visitCount_blankStage12] decide #2: itinerary blankStage12 4 = axisEdge (closure)
  BlankStage1213.lean:100 [visitCount_blankStage12] decide #3: ∀ m, m < 4 → 0 < m → itinerary blankStage12 m ≠ axisEdge (first return)
  BlankStage1213.lean:100 [visitCount_blankStage12] decide #4: (List.range 4).map (fun k => (itinerary blankStage12 k).cell) = blankCoreTrace.map HalfEdge.cell (the cell list of one period)
  BlankStage1213.lean:103 [visitCount_blankStage12] decide #5: ∀ y, y ∈ blankCore → (blankCoreTrace.map HalfEdge.cell).count y = 1 (closed over the list)
  BlankStage1213.lean:106 [visitCount_blankStage12] decide #6: ∀ y, y ∈ blankCoreTrace.map HalfEdge.cell → y ∈ blankCore (closed inclusion)
  BlankStage1213.lean:117 [lapSymbols_blankStage12] decide #1: ∀ y, y ∈ blankTwo12 → y ∉ blankCore (closed)
  BlankStage1213.lean:118 [lapSymbols_blankStage12] decide #2: ∀ y, y ∈ blankOne12 → y ∉ blankCore (closed)
  BlankStage1213.lean:120 [lapSymbols_blankStage12] decide #3: (0 : Symbol) + increment 1 = 1 (a core cell)
  BlankStage1213.lean:129 [itinerary_blankStage13_trace] decide #1: the whole statement: indices 0-4 of the FROZEN itinerary of blankStage13 equal blankCoreTrace ++ [axisEdge]
  BlankStage1213.lean:134 [exists_lap_blankStage13] decide #1: 0 < 4
  BlankStage1213.lean:134 [exists_lap_blankStage13] decide #2: itinerary blankStage13 4 = axisEdge (closure)
  BlankStage1213.lean:134 [exists_lap_blankStage13] decide #3: ∀ m, m < 4 → 0 < m → itinerary blankStage13 m ≠ axisEdge (first return)
  BlankStage1213.lean:140 [visitCount_blankStage13] decide #1: 0 < 4
  BlankStage1213.lean:140 [visitCount_blankStage13] decide #2: itinerary blankStage13 4 = axisEdge (closure)
  BlankStage1213.lean:140 [visitCount_blankStage13] decide #3: ∀ m, m < 4 → 0 < m → itinerary blankStage13 m ≠ axisEdge (first return)
  BlankStage1213.lean:140 [visitCount_blankStage13] decide #4: (List.range 4).map (fun k => (itinerary blankStage13 k).cell) = blankCoreTrace.map HalfEdge.cell (the cell list of one period)
  BlankStage1213.lean:143 [visitCount_blankStage13] decide #5: ∀ y, y ∈ blankCore → (blankCoreTrace.map HalfEdge.cell).count y = 1 (closed over the list)
  BlankStage1213.lean:146 [visitCount_blankStage13] decide #6: ∀ y, y ∈ blankCoreTrace.map HalfEdge.cell → y ∈ blankCore (closed inclusion)
  BlankStage1213.lean:155 [visitedIter_twelve_blank] decide #1: not a tactic: the Bool `decide (0 < visitCount (lapIter 11 blank) x)` of the definition of lapVisited, written out in the `show`
  BlankStage1213.lean:163 [visitedIter_twelve_blank] decide #2: ∀ y, y ∈ blankStage11Trace.map HalfEdge.cell → y ∈ blankCore ∨ y ∈ blankRing ∨ y ∈ blankLap10Trace.map HalfEdge.cell (closed over the list)
  BlankStage1213.lean:175 [visitedIter_thirteen_blank] decide #1: not a tactic: the Bool `decide (0 < visitCount (lapIter 12 blank) x)` of the definition of lapVisited, written out in the `show`
  Stage13ResidualTarget.lean:54 [stage13_odd_iff] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show parity (if x ∈ blankCore then 1 else if x ∈ blankTwo12 then 2 else if x ∈ blankOne12 then 1 else 0) = 1 ↔
  Stage13ResidualTarget.lean:100 [isCornerCell_stage13_iff] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show visitedIter 13 blank emptyVisited y =
  Stage13ResidualTarget.lean:58 [stage13_odd_iff] decide #1: parity 1 = 1 (a core cell)
  Stage13ResidualTarget.lean:62 [stage13_odd_iff] decide #2: ∀ y, y ∈ blankTwo12 → y ∉ blankOne12 (closed)
  Stage13ResidualTarget.lean:63 [stage13_odd_iff] decide #3: ¬ parity 2 = 1 (a cell of blankTwo12)
  Stage13ResidualTarget.lean:67 [stage13_odd_iff] decide #4: parity 1 = 1 (a cell of blankOne12)
  Stage13ResidualTarget.lean:69 [stage13_odd_iff] decide #5: ¬ parity 0 = 1 (any other cell)
  Stage13ResidualTarget.lean:93 [stage13_odd_off_iff] decide #1: ∀ y, y ∈ blankOne12 → ¬ y ∈ blankCore (closed)
  Stage13ResidualTarget.lean:98 [isCornerCell_stage13_iff] decide #1: not a tactic: the Bool `decide (y ∈ blankCore ∨ y ∈ blankRing ∨ y ∈ blankLap10Trace.map HalfEdge.cell)` in the statement of the local hV
  Stage13ResidualTarget.lean:101 [isCornerCell_stage13_iff] decide #2: not a tactic: the same Bool written out in the `show` of hV
  Stage13ResidualTarget.lean:112 [isCornerCell_stage13_iff] decide #3: the closed corner table: ∀ x, x ∈ blankLap10Trace.map HalfEdge.cell → (the pairs condition of isCornerCell_iff_pairs for the Boolean V13 at x ↔ x ∈ stage13Corners) (after revert)
  Stage13ResidualTarget.lean:114 [isCornerCell_stage13_iff] decide #4: ∀ y, y ∈ blankCore → y ∈ blankLap10Trace.map HalfEdge.cell (closed inclusion)
  Stage13ResidualTarget.lean:116 [isCornerCell_stage13_iff] decide #5: ∀ y, y ∈ blankRing → y ∈ blankLap10Trace.map HalfEdge.cell (closed inclusion)
  Stage13ResidualTarget.lean:124 [isCornerCell_stage13_iff] decide #6: ∀ y, y ∈ stage13Corners → y ∈ blankLap10Trace.map HalfEdge.cell (closed inclusion)
  Stage13ResidualTarget.lean:134 [stage13_candidate_component] decide #1: the two orbit lists of length 4 (of stage13Candidate and of cross stage13Candidate, in the frozen stage-13 tiling) concatenated equal loopHalfEdges (0, 2)
  Stage13ResidualTarget.lean:139 [stage13_candidate_component] decide #2: 0 < 4 (positive period, orbit of the candidate)
  Stage13ResidualTarget.lean:140 [stage13_candidate_component] decide #3: (tiling blankStage13).curveGraph.power 4 stage13Candidate = stage13Candidate (period)
  Stage13ResidualTarget.lean:142 [stage13_candidate_component] decide #4: 0 < 4 (positive period, orbit of the crossing partner)
  Stage13ResidualTarget.lean:143 [stage13_candidate_component] decide #5: (tiling blankStage13).curveGraph.power 4 (cross stage13Candidate) = cross stage13Candidate (period)
  Stage13ResidualTarget.lean:160 [stage13_candidate_visited] decide #1: ∀ r, r ∈ loopHalfEdges (0, 2) → r.cell ∈ blankCore ∨ r.cell ∈ blankRing ∨ r.cell ∈ blankLap10Trace.map HalfEdge.cell (closed)
  Stage13ResidualTarget.lean:168 [stage13_candidate_off_gamma] decide #1: ∀ r, r ∈ loopHalfEdges (0, 2) → r.cell ∉ blankCore (closed)
  Stage13ResidualTarget.lean:175 [stage13_candidate_not_meetsLine] decide #1: ∀ r, r ∈ loopHalfEdges (0, 2) → (midpoint r).2 ≠ -1 (closed)
  Stage13ResidualTarget.lean:181 [stage13_candidate_above] decide #1: ∀ r, r ∈ loopHalfEdges (0, 2) → 0 ≤ r.cell.2 (closed)
  Stage13ResidualTarget.lean:187 [stage13_candidate_odd] decide #1: ∀ r, r ∈ loopHalfEdges (0, 2) → r.cell ∈ blankOne12 (closed)
  Stage13ResidualTarget.lean:194 [stage13_candidate_no_corner] decide #1: ∀ r, r ∈ loopHalfEdges (0, 2) → r.cell ∉ stage13Corners (closed)
  Stage13ResidualTarget.lean:259 [stage13_candidate_cases] decide #1: ∀ y, y ∈ blankOne12 → ⟨y, Side.north⟩ ∈ loopHalfEdges (0, 2) ∨ y.2 < 0 ∨ ∃ q, q ∈ stage13Nearby ⟨y, Side.north⟩ ∧ (parity (blankStage13 q.cell) = 0 ∨ q.cell ∈ blankCore ∨ q.cell ∈ stage13Corners) (closed over the list; the frozen stage-13 tiling at explicit half-edges)
  Stage13ResidualTarget.lean:262 [stage13_candidate_cases] decide #2: ∀ y, y ∈ blankOne12 → ⟨y, Side.east⟩ ∈ loopHalfEdges (0, 2) ∨ y.2 < 0 ∨ ∃ q, q ∈ stage13Nearby ⟨y, Side.east⟩ ∧ (parity (blankStage13 q.cell) = 0 ∨ q.cell ∈ blankCore ∨ q.cell ∈ stage13Corners) (closed over the list; the frozen stage-13 tiling at explicit half-edges)
  Stage13ResidualTarget.lean:265 [stage13_candidate_cases] decide #3: ∀ y, y ∈ blankOne12 → ⟨y, Side.south⟩ ∈ loopHalfEdges (0, 2) ∨ y.2 < 0 ∨ ∃ q, q ∈ stage13Nearby ⟨y, Side.south⟩ ∧ (parity (blankStage13 q.cell) = 0 ∨ q.cell ∈ blankCore ∨ q.cell ∈ stage13Corners) (closed over the list; the frozen stage-13 tiling at explicit half-edges)
  Stage13ResidualTarget.lean:268 [stage13_candidate_cases] decide #4: ∀ y, y ∈ blankOne12 → ⟨y, Side.west⟩ ∈ loopHalfEdges (0, 2) ∨ y.2 < 0 ∨ ∃ q, q ∈ stage13Nearby ⟨y, Side.west⟩ ∧ (parity (blankStage13 q.cell) = 0 ∨ q.cell ∈ blankCore ∨ q.cell ∈ stage13Corners) (closed over the list; the frozen stage-13 tiling at explicit half-edges)
  Stage13ResidualTarget.lean:295 [stage13_residual_only_on_candidate_loop] decide #1: ¬ (0 : Parity) = 1 (the closing absurdity, after 0 = 1 is obtained from an even nearby cell and clause (d))
  Stage13Lookahead.lean:43 [lapSymbols_blankStage13] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show blankStage13 x + increment (visitCount blankStage13 x) = blankStage14 x
  Stage13Lookahead.lean:45 [lapSymbols_blankStage13] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show (if x ∈ blankCore then (1 : Symbol) else if x ∈ blankTwo12 then 2 else if x ∈ blankOne12 then 1 else 0) +
  Stage13Lookahead.lean:50 [lapSymbols_blankStage13] decide #1: (1 : Symbol) + increment 1 = 2 (a core cell)
  Stage13Lookahead.lean:59 [itinerary_blankStage14_trace] decide #1: the whole statement: indices 0-4 of the FROZEN itinerary of blankStage14 equal blankEastTrace ++ [axisEdge]
  Stage13Lookahead.lean:64 [exists_lap_blankStage14] decide #1: 0 < 4
  Stage13Lookahead.lean:64 [exists_lap_blankStage14] decide #2: itinerary blankStage14 4 = axisEdge (closure)
  Stage13Lookahead.lean:64 [exists_lap_blankStage14] decide #3: ∀ m, m < 4 → 0 < m → itinerary blankStage14 m ≠ axisEdge (first return)
  Stage13Lookahead.lean:70 [visitCount_blankStage14] decide #1: 0 < 4
  Stage13Lookahead.lean:70 [visitCount_blankStage14] decide #2: itinerary blankStage14 4 = axisEdge (closure)
  Stage13Lookahead.lean:70 [visitCount_blankStage14] decide #3: ∀ m, m < 4 → 0 < m → itinerary blankStage14 m ≠ axisEdge (first return)
  Stage13Lookahead.lean:70 [visitCount_blankStage14] decide #4: (List.range 4).map (fun k => (itinerary blankStage14 k).cell) = blankEastTrace.map HalfEdge.cell (the cell list of one period)
  Stage13Lookahead.lean:73 [visitCount_blankStage14] decide #5: ∀ y, y ∈ blankEast → (blankEastTrace.map HalfEdge.cell).count y = 1 (closed over the list)
  Stage13Lookahead.lean:76 [visitCount_blankStage14] decide #6: ∀ y, y ∈ blankEastTrace.map HalfEdge.cell → y ∈ blankEast (closed inclusion)
  Stage13Lookahead.lean:100 [stage14_no_attachment] decide #1: ¬ (0 : Nat) = 1 (a cell off blankEast has count 0, not 1)
  Stage13Lookahead.lean:102 [stage14_no_attachment] decide #2: ∀ y, y ∈ blankEast → parity (blankStage14 y) ≠ 1 (closed: the stage-14 symbol 2 on blankEast)
  Stage13Lookahead.lean:104 [stage14_no_attachment] decide #3: ¬ (1 : Nat) = 2 (the count-2 alternative of exchanged_iff)
  Stage13Lookahead.lean:119 [stage13_candidate_off_next_gamma] decide #1: ∀ r, r ∈ loopHalfEdges (0, 2) → r.cell ∉ blankEast (closed)
  Stage13Lookahead.lean:143 [blankResidualOccurrence_thirteen] decide #1: 13 % 2 = 1
  Stage13Lookahead.lean:157 [blankResidualOccurrence_thirteen_iff] decide #1: 13 % 2 = 1
  totals per module and token (each decide occurrence counted once; show lines counted once each): BlankStage1213 decide 34, BlankStage1213 show 6, Stage13Lookahead decide 17, Stage13Lookahead show 2, Stage13ResidualTarget decide 28, Stage13ResidualTarget show 2

PART 2: every code line where a hypothesis or goal of type AllOddCornerFreeResidual, BlankResidualOccurrence or StageAnchorFree occurs (statement, introduction, destructuring, projection, application, goal split), with the components used.
  Stage13ResidualTarget.lean:206 [allOddCornerFreeResidual_of_connected] statement: AllOddCornerFreeResidual σ V p → AllOddCornerFreeResidual σ V q for any σ, V (σ a variable; its type contains the two lookahead conjuncts of StageAnchorFree (¬ GammaCell and ¬ CompanionCell of lapSymbols of the field); the names the elaborator unfolds for the theorem: elaboration_diagnostics.txt)
      | theorem allOddCornerFreeResidual_of_connected : ∀ (σ : SymbolField) (V : Cell → Bool) (p q : LatticeHalfEdge), (tiling σ).CurveConnected p q → AllOddC
  Stage13ResidualTarget.lean:207 [allOddCornerFreeResidual_of_connected] h : AllOddCornerFreeResidual σ V p introduced
      | intro σ V p q hpq h
  Stage13ResidualTarget.lean:208 [allOddCornerFreeResidual_of_connected] h DESTRUCTURED into its five clauses: hK (StageAnchorFree σ V p, its type contains the two lookahead conjuncts of StageAnchorFree (¬ GammaCell and ¬ CompanionCell of lapSymbols of the field); the names the elaborator unfolds for the theorem: elaboration_diagnostics.txt), hL (b), hA (c), hO (d), hC (e)
      | obtain ⟨hK, hL, hA, hO, hC⟩ := h
  Stage13ResidualTarget.lean:209 [allOddCornerFreeResidual_of_connected] the GOAL AllOddCornerFreeResidual σ V q split into its five clauses
      | refine ⟨?_, ?_, ?_, ?_, ?_⟩
  Stage13ResidualTarget.lean:211 [allOddCornerFreeResidual_of_connected] hK APPLIED at a cell w of the component of q (connected to p); its whole four-conjunct value is returned for the same cell (no conjunct is projected)
      | exact hK w s ((tiling σ).curveGraph.connected_trans hpq hw)
  Stage13ResidualTarget.lean:213 [allOddCornerFreeResidual_of_connected] hL (clause (b)) applied, through the reviewed meetsLine_iff_of_connected
      | exact hL ((meetsLine_iff_of_connected (tiling σ) hpq).mpr hm)
  Stage13ResidualTarget.lean:215 [allOddCornerFreeResidual_of_connected] hA (clause (c)) applied at a half-edge r
      | exact hA r ((tiling σ).curveGraph.connected_trans hpq hr)
  Stage13ResidualTarget.lean:217 [allOddCornerFreeResidual_of_connected] hO (clause (d)) applied at a cell w
      | exact hO w s ((tiling σ).curveGraph.connected_trans hpq hw)
  Stage13ResidualTarget.lean:219 [allOddCornerFreeResidual_of_connected] hC (clause (e)) applied at a cell w
      | exact hC w s ((tiling σ).curveGraph.connected_trans hpq hw)
  Stage13ResidualTarget.lean:285 [stage13_residual_only_on_candidate_loop] statement: AllOddCornerFreeResidual (lapIter 13 blank) (visitedIter 13 blank emptyVisited) p → p ∈ loopHalfEdges (0, 2) (its type contains the two lookahead conjuncts of StageAnchorFree (¬ GammaCell and ¬ CompanionCell of lapSymbols of the field); the names the elaborator unfolds for the theorem: elaboration_diagnostics.txt)
      | theorem stage13_residual_only_on_candidate_loop : ∀ p : LatticeHalfEdge, AllOddCornerFreeResidual (lapIter 13 blank) (visitedIter 13 blank emptyVisite
  Stage13ResidualTarget.lean:286 [stage13_residual_only_on_candidate_loop] h : AllOddCornerFreeResidual σ₁₃ V₁₃ p introduced
      | intro p h
  Stage13ResidualTarget.lean:287 [stage13_residual_only_on_candidate_loop] h passed WHOLE to the reviewed allOddCornerFreeResidual_own_cell (Stage5ResidualTarget.lean:68; it uses clause (d) and the second conjunct of StageAnchorFree at p's own cell); its result has no lookahead term
      | obtain ⟨hodd, hoff⟩ := allOddCornerFreeResidual_own_cell _ _ p h
  Stage13ResidualTarget.lean:289 [stage13_residual_only_on_candidate_loop] h DESTRUCTURED: hK (StageAnchorFree, its type contains the two lookahead conjuncts of StageAnchorFree (¬ GammaCell and ¬ CompanionCell of lapSymbols of the field); the names the elaborator unfolds for the theorem: elaboration_diagnostics.txt), clause (b) bound as _, hA (c), hO (d), hC (e)
      | obtain ⟨hK, _, hA, hO, hC⟩ := h
  Stage13ResidualTarget.lean:292 [stage13_residual_only_on_candidate_loop] hA (clause (c)) applied at p itself
      | · exact absurd (hA p (.refl _)) (Int.not_le.mpr hb)
  Stage13ResidualTarget.lean:295 [stage13_residual_only_on_candidate_loop] hO (clause (d)) applied at the nearby half-edge q
      | · exact absurd (h0.symm.trans (hO q.cell q.side hpq)) (by decide)
  Stage13ResidualTarget.lean:296 [stage13_residual_only_on_candidate_loop] hK APPLIED at the nearby half-edge q and PROJECTED by .2.1: only the second conjunct (¬ GammaCell σ₁₃ at q's cell) is used; the type of hK q.cell q.side hpq holds the lookahead conjuncts; no .2.2 (the elaborator's reduction list for this theorem holds StageAnchorFree ↦ 4 and GammaCell ↦ 1 and no lapSymbols, CompanionCell or OnCompanion: elaboration_diagnostics.txt)
      | · exact absurd h1 (hK q.cell q.side hpq).2.1
  Stage13ResidualTarget.lean:297 [stage13_residual_only_on_candidate_loop] hC (clause (e)) applied at the nearby half-edge q
      | · exact absurd h2 (hC q.cell q.side hpq)
  Stage13Lookahead.lean:131 [stage13_candidate_stageAnchorFree] statement: StageAnchorFree (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Candidate (the type names the lookahead conjuncts; the elaborator's lists for this theorem hold StageAnchorFree and no lapSymbols: elaboration_diagnostics.txt)
      | theorem stage13_candidate_stageAnchorFree : StageAnchorFree (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Candidate := by
  Stage13Lookahead.lean:132 [stage13_candidate_stageAnchorFree] the GOAL StageAnchorFree ... unfolded by intro to its binders (w, s, h : the CurveConnected hypothesis)
      | intro w s h
  Stage13Lookahead.lean:133 [stage13_candidate_stageAnchorFree] the four conjuncts constructed at the cell w: [S18], [S19] (stage 13), [S37], [S38] (the lookahead conjuncts)
      | exact ⟨stage13_candidate_visited w s h, stage13_candidate_off_gamma w s h, stage13_candidate_off_next_gamma w s h,
  Stage13Lookahead.lean:137 [stage13_candidate_residual] statement: AllOddCornerFreeResidual (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Candidate
      | theorem stage13_candidate_residual : AllOddCornerFreeResidual (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Candidate :=
  Stage13Lookahead.lean:138 [stage13_candidate_residual] the five clauses constructed: [S39], [S20], [S21], [S22], [S23]
      | ⟨stage13_candidate_stageAnchorFree, stage13_candidate_not_meetsLine, stage13_candidate_above, stage13_candidate_odd,
  Stage13Lookahead.lean:142 [blankResidualOccurrence_thirteen] statement: BlankResidualOccurrence 13 stage13Candidate
      | theorem blankResidualOccurrence_thirteen : BlankResidualOccurrence 13 stage13Candidate :=
  Stage13Lookahead.lean:143 [blankResidualOccurrence_thirteen] the two components constructed: 13 % 2 = 1 by decide, [S40]
      | ⟨by decide, stage13_candidate_residual⟩
  Stage13Lookahead.lean:146 [exists_blankResidualOccurrence_thirteen] statement: ∃ p, BlankResidualOccurrence 13 p
      | theorem exists_blankResidualOccurrence_thirteen : ∃ p : LatticeHalfEdge, BlankResidualOccurrence 13 p :=
  Stage13Lookahead.lean:147 [exists_blankResidualOccurrence_thirteen] the witness and [S41]
      | ⟨stage13Candidate, blankResidualOccurrence_thirteen⟩
  Stage13Lookahead.lean:151 [blankResidualOccurrence_thirteen_iff] statement: BlankResidualOccurrence 13 p ↔ p ∈ loopHalfEdges (0, 2) for every p
      | theorem blankResidualOccurrence_thirteen_iff : ∀ p : LatticeHalfEdge, BlankResidualOccurrence 13 p ↔ p ∈ loopHalfEdges (0, 2) := by
  Stage13Lookahead.lean:154 [blankResidualOccurrence_thirteen_iff] h : BlankResidualOccurrence 13 p introduced
      | · intro h
  Stage13Lookahead.lean:155 [blankResidualOccurrence_thirteen_iff] h PROJECTED: h.2, the AllOddCornerFreeResidual component, passed WHOLE to [S28]; h.1 (13 % 2 = 1) not used
      | exact stage13_residual_only_on_candidate_loop p h.2
  Stage13Lookahead.lean:157 [blankResidualOccurrence_thirteen_iff] the GOAL BlankResidualOccurrence 13 p constructed: 13 % 2 = 1 by decide and [S25] transporting [S40] along [S17]
      | exact ⟨by decide, allOddCornerFreeResidual_of_connected _ _ stage13Candidate p
  Stage13Lookahead.lean:162 [blankResidualOccurrence_first_at_thirteen] statement: (∃ p, BlankResidualOccurrence 13 p) ∧ ∀ r p, BlankResidualOccurrence r p → 13 ≤ r
      | theorem blankResidualOccurrence_first_at_thirteen : (∃ p : LatticeHalfEdge, BlankResidualOccurrence 13 p) ∧ ∀ (r : Nat) (p : LatticeHalfEdge), BlankRe
  Stage13Lookahead.lean:163 [blankResidualOccurrence_first_at_thirteen] the pair [S42] and the reviewed blankResidualOccurrence_lower_bound_thirteen (Stage11ResidualTarget.lean:156)
      | ⟨exists_blankResidualOccurrence_thirteen, blankResidualOccurrence_lower_bound_thirteen⟩

PART 3: every code line that applies lapSymbols or lapVisited, unfolds lapSymbols in a `show`, or names Exchanged, exchanged_iff, AttachedAt, OnCompanion or CompanionCell, with the field it concerns.
  BlankStage1213.lean:55 [lapSymbols_blankStage11] statement: lapSymbols blankStage11 = blankStage12 (lap 11, the stage-11 field)
      | theorem lapSymbols_blankStage11 : lapSymbols blankStage11 = blankStage12 := by
  BlankStage1213.lean:57 [lapSymbols_blankStage11] lapSymbols of the STAGE-11 field unfolded at x by `show`
      | show blankStage11 x + increment (visitCount blankStage11 x) = blankStage12 x
  BlankStage1213.lean:86 [lapIter_twelve_blank] congrArg lapSymbols of lapIter 11 blank = blankStage11 (stage 11)
      | (lapIter_succ' 11 blank).trans ((congrArg lapSymbols lapIter_eleven_blank).trans lapSymbols_blankStage11)
  BlankStage1213.lean:109 [lapSymbols_blankStage12] statement: lapSymbols blankStage12 = blankStage13 (lap 12, the stage-12 field)
      | theorem lapSymbols_blankStage12 : lapSymbols blankStage12 = blankStage13 := by
  BlankStage1213.lean:111 [lapSymbols_blankStage12] lapSymbols of the STAGE-12 field unfolded at x by `show`
      | show blankStage12 x + increment (visitCount blankStage12 x) = blankStage13 x
  BlankStage1213.lean:126 [lapIter_thirteen_blank] congrArg lapSymbols of lapIter 12 blank = blankStage12 (stage 12)
      | (lapIter_succ' 12 blank).trans ((congrArg lapSymbols lapIter_twelve_blank).trans lapSymbols_blankStage12)
  BlankStage1213.lean:152 [visitedIter_twelve_blank] lapVisited of the STAGE-11 field (the reviewed visitedIter_succ' 11)
      | have h12 : visitedIter 12 blank emptyVisited = lapVisited (lapIter 11 blank) (visitedIter 11 blank emptyVisited) :=
  BlankStage1213.lean:172 [visitedIter_thirteen_blank] lapVisited of the STAGE-12 field (the reviewed visitedIter_succ' 12)
      | have h13 : visitedIter 13 blank emptyVisited = lapVisited (lapIter 12 blank) (visitedIter 12 blank emptyVisited) :=
  Stage13Lookahead.lean:41 [lapSymbols_blankStage13] statement: lapSymbols blankStage13 = blankStage14 (lap 13, the stage-13 field; after the gate)
      | theorem lapSymbols_blankStage13 : lapSymbols blankStage13 = blankStage14 := by
  Stage13Lookahead.lean:43 [lapSymbols_blankStage13] lapSymbols of the STAGE-13 field unfolded at x by `show`
      | show blankStage13 x + increment (visitCount blankStage13 x) = blankStage14 x
  Stage13Lookahead.lean:56 [lapIter_fourteen_blank] congrArg lapSymbols of lapIter 13 blank = blankStage13 (stage 13)
      | (lapIter_succ' 13 blank).trans ((congrArg lapSymbols lapIter_thirteen_blank).trans lapSymbols_blankStage13)
  Stage13Lookahead.lean:91 [stage14_no_attachment] statement: ¬ AttachedAt (lapIter 14 blank) x u for every x, u (the stage-14 field; the definition of AttachedAt names Exchanged)
      | theorem stage14_no_attachment : ∀ (x : Cell) (u : Side), ¬ AttachedAt (lapIter 14 blank) x u := by
  Stage13Lookahead.lean:93 [stage14_no_attachment] h : AttachedAt (lapIter 14 blank) x u rewritten to AttachedAt blankStage14 x u
      | rw [lapIter_fourteen_blank] at h
  Stage13Lookahead.lean:94 [stage14_no_attachment] AttachedAt blankStage14 x u DESTRUCTURED: hv (visit count 1), hex : Exchanged blankStage14 x, the third conjunct (¬ OnGamma) bound as _; no tactic of the proof is `unfold`, but the elaborator's reduction list for this theorem holds Exchanged ↦ 2 (elaboration_diagnostics.txt)
      | obtain ⟨hv, hex, _⟩ := h
  Stage13Lookahead.lean:101 [stage14_no_attachment] the exchange-site predicate of the STAGE-14 field at x (x ∈ blankEast, from hv) decided through the reviewed criterion exchanged_iff (Lap.lean:153): (count 1 and odd stage-14 symbol) or count 2. No text of the module forms the symbol after lap 14; in elaborating this theorem Lean unfolds the definition Exchanged (Exchanged ↦ 2), whose body (Lap.lean:92) names rotorOf (lapSymbols blankStage14 x) at the variable cell x; its lists for this theorem hold no lapSymbols, increment, visitCount or rotorOf, and the kernel's list holds no Exchanged (elaboration_diagnostics.txt)
      | rcases (exchanged_iff blankStage14 x).mp hex with ⟨_, hp⟩ | h2
  Stage13Lookahead.lean:108 [stage14_no_companionCell] statement: ¬ CompanionCell (lapIter 14 blank) w for every w (the stage-14 field)
      | theorem stage14_no_companionCell : ∀ w : Cell, ¬ CompanionCell (lapIter 14 blank) w := by
  Stage13Lookahead.lean:110 [stage14_no_companionCell] CompanionCell (lapIter 14 blank) w DESTRUCTURED to OnCompanion and its AttachedAt (lapIter 14 blank) x u (ha); the side and the connection bound as _
      | obtain ⟨_, x, u, ha, _⟩ := h
  Stage13Lookahead.lean:115 [stage13_candidate_off_next_gamma] statement: ¬ GammaCell (lapSymbols (lapIter 13 blank)) w on the candidate component (the field after lap 13)
      | theorem stage13_candidate_off_next_gamma : ∀ (w : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨w, s⟩ → ¬ GammaCell (
  Stage13Lookahead.lean:117 [stage13_candidate_off_next_gamma] lapSymbols (lapIter 13 blank) identified with lapIter 14 blank by the reviewed lapIter_succ' 13
      | have h14 : lapSymbols (lapIter 13 blank) = lapIter 14 blank := (lapIter_succ' 13 blank).symm
  Stage13Lookahead.lean:124 [stage13_candidate_no_next_companion] statement: ¬ CompanionCell (lapSymbols (lapIter 13 blank)) w on the candidate component (the field after lap 13)
      | theorem stage13_candidate_no_next_companion : ∀ (w : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨w, s⟩ → ¬ Companio
  Stage13Lookahead.lean:126 [stage13_candidate_no_next_companion] lapSymbols (lapIter 13 blank) identified with lapIter 14 blank by the reviewed lapIter_succ' 13
      | have h14 : lapSymbols (lapIter 13 blank) = lapIter 14 blank := (lapIter_succ' 13 blank).symm

Numeric projections in the code of the new modules (.1, .2, .2.1, ...): Stage13ResidualTarget.lean:119 h.1, Stage13ResidualTarget.lean:175 ).2, Stage13ResidualTarget.lean:296 ).2.1, Stage13Lookahead.lean:155 h.2

The predicate names AllOddCornerFreeResidual / BlankResidualOccurrence / StageAnchorFree in the CODE of BlankStage1213.lean (expected none): []

files opened: /Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/BlankStage1213.lean, /Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/Stage13ResidualTarget.lean, /Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/Stage13Lookahead.lean

PROBLEMS: none
EVALUATION SITES PASS
```

## 6. Summary of the sites

- `decide`: 79 occurrences (BlankStage1213 34, Stage13ResidualTarget 28, Stage13Lookahead 17), each with its goal in
  Section 5; four are the Bool `decide` of a definition written out in a `show` or a local statement, not tactics.
  `rfl`, `unfold`, `simp`, `subst`: none. `show`: 10 lines, definitional restatements (Section 5).
- `set_option`: none in the modules. The necessity test is round AR1 (compile_rounds.txt): the three module texts
  without any option compiled with no error but the deliberate one.
- Lookahead terms in a type (Part 2 of Section 5): the statements and hypotheses of [S25] and [S28] (a hypothesis
  of type `AllOddCornerFreeResidual`, destructured; in [S28] its `StageAnchorFree` component is used only through
  `.2.1`, the second conjunct, at a nearby half-edge; no `.2.2` anywhere in Stage13ResidualTarget.lean), and
  [S39]-[S44] in Stage13Lookahead.lean, where the two lookahead conjuncts are proved by [S37] and [S38]. The
  elaborator's reduction lists (elaboration_diagnostics.txt) hold `StageAnchorFree` for [S25], [S28], [S39], [S40]
  and `GammaCell` for [S27], [S28]; they hold `lapSymbols` and `increment` for [S1], [S6], [S29] only.
- `lapSymbols` (Part 3 of Section 5): applied to `blankStage11` ([S1]), `blankStage12` ([S6]) and `blankStage13`
  ([S29]), each unfolded at x by a `show`; `congrArg lapSymbols` in [S2], [S7], [S30]; `lapSymbols (lapIter 13 blank)`
  in the statements of [S37], [S38], identified with `lapIter 14 blank` by `lapIter_succ' 13`. The texts
  `lapSymbols blankStage14`, `lapSymbols (lapIter 14` and `blankStage14 <term> + increment` occur nowhere in the
  modules (amendment A1; scope scan (b3)).
- `Exchanged`, `AttachedAt`, `CompanionCell`: only in Stage13Lookahead.lean, [S35] and [S36] (Part 3). `AttachedAt`
  (stage-14 field) is destructured in [S35]; its `Exchanged blankStage14 x` component is decided through the reviewed
  `exchanged_iff` (Lap.lean:153) for x in `blankEast`, with the closed fact that the stage-14 symbol is even on
  `blankEast` (a `decide` over the four cells (0, 0), (1, 0), (1, -1), (0, -1) of `parity (blankStage14 y) ≠ 1`). No
  tactic of the modules is `unfold`, and no text of a new module forms a symbol after lap 14. In elaborating [S35],
  however, Lean unfolds the definition `Exchanged` (Lap.lean:92): the reduction list for [S35] holds `Exchanged ↦ 2`
  among its 21 names (with `AttachedAt ↦ 6`, `blankStage14 ↦ 4`, `parity ↦ 4`), and the body of `Exchanged` names
  the symbol after lap 14 at the variable cell x, `rotorOf (lapSymbols blankStage14 x)`; the lists for [S35] hold no
  `lapSymbols`, `increment`, `visitCount` or `rotorOf`, and the kernel's list for [S35] holds no `Exchanged`
  (elaboration_diagnostics.txt; Section 7). `CompanionCell` (stage-14 field) is destructured in [S36] down to its
  `AttachedAt`.

## 7. Every evaluation of the exchange-site predicate of the stage-14 field

- Module: [S35] through `exchanged_iff`, at the cells of `blankEast` (from the visit count 1), as in Section 6.
- Elaboration of [S35] (correction round A2; its verbatim copy A/diag/diag_S35.lean, compiled alone in the batch
  22:57:10-22:57:32 GMT): the reduction list (21 names) holds `Exchanged ↦ 2`, `AttachedAt ↦ 6`, `blankStage14 ↦ 4`
  and `parity ↦ 4`; the definition `Exchanged` (Lap.lean:92) is `rotorOf (lapSymbols σ x) ≠ rotorOf (σ x)`, here
  with σ = `blankStage14` at the variable cell x; no `lapSymbols`, `increment`, `visitCount` or `rotorOf` is listed
  for [S35], and the kernel's list (81 names) holds no `Exchanged`. The watched names, verbatim from
  elaboration_diagnostics.txt:

```
Listed for (watched names, in any message; matched after removing a leading TurmiteLean.Parity. or
TurmiteLean.):
  Exchanged        reduction: [S35]; kernel: none
  AttachedAt       reduction: [S35] [S36]; kernel: [S35]
  OnCompanion      reduction: [S36]; kernel: [S36]
  CompanionCell    reduction: [S36]; kernel: [S36]
  GammaCell        reduction: [S27] [S28]; kernel: none
  OnGamma          reduction: none; kernel: none
  StageAnchorFree  reduction: [S25] [S28] [S39] [S40]; kernel: [S25] [S28] [S39]
  lapSymbols       reduction: [S1] [S6] [S29]; kernel: [S1] [S6] [S29]
  lapVisited       reduction: [S11] [S12]; kernel: [S11] [S12]
  increment        reduction: [S1] [S6] [S29]; kernel: [S1] [S6] [S29]
  visitCount       reduction: none; kernel: none
  rotorOf          reduction: [S3] [S4] [S5] [S8] [S9] [S10] [S17] [S27] [S31] [S32] [S33]; kernel: [S3] [S4] [S5] [S8] [S9] [S10] [S17] [S27] [S31] [S32] [S33]
  itinerary        reduction: [S3] [S4] [S5] [S8] [S9] [S10] [S31] [S32] [S33]; kernel: [S3] [S4] [S5] [S8] [S9] [S10] [S31] [S32] [S33]
  tiling           reduction: [S3] [S4] [S5] [S8] [S9] [S10] [S17] [S27] [S31] [S32] [S33]; kernel: [S3] [S4] [S5] [S8] [S9] [S10] [S17] [S27] [S31] [S32] [S33]
  lapIter          reduction: none; kernel: none
  visitedIter      reduction: none; kernel: none
```
- Scratch, Phase 0 (own_eval14.lean, F6, after my gate record): the reviewed criterion ((count 1 and odd) or count
  2) at the four cells passed once, (0, -1), (0, 0), (1, -1), (1, 0): false at each.
- Thought (between the 20:17:21 and 20:18:21 readings, after my gate record): the criterion, and once literally by
  the definition of `Exchanged`, forming the symbol after lap 14 at those four cells only (2 + increment 1 = 3,
  `rotorOf 3 = rotorOf 2`): false at each (A/clock.txt 20:22:55).
- Controls and companions: K22 and K23 (rejected proofs) made the elaborator unfold `AttachedAt` (K22) and
  `CompanionCell` (K23) while comparing types; `Exchanged` is not among the declarations their diagnostics list as
  unfolded. The companions K22 and K23 apply [S35] and [S36] at the cell (0, 0).
- Nowhere else in my files and logs; of the diagnostics I ran (the 44 copies of correction round A2, the 32
  controls), only those of [S35] list `Exchanged`.

## 8. Scratch files with a stage computation (each compiled from the repository by `lake env lean`)

Phase 0 (own_classification.md (j) gives the bounds and the exact objects of every #eval):
- own_eval.lean: R1 20:11:25-20:11:33, BEFORE my gate record; 23 #eval, 10 closed `decide` examples; stand-in lap on
  the reviewed stage-11 field and my stage-12 field only. Bounds: first returns 1..1000, period listings 21 and 5,
  orbit periods 1..1000, alternating distances 0..63, the box [-8, 7]^2.
- gate_proof.lean (R2 20:15:39-20:15:42), gate_proof_tailprobe.lean (R3, a copy with a false example),
  gate_proof_fullname_probe.lean (R4, a copy with a second #print): BEFORE my gate record; kernel-checked theorems
  only, no #eval; stage numerals 11, 12, 13.
- own_eval14.lean: R5 20:19:56-20:19:59, AFTER my gate record; 8 #eval; the stand-in lap on my stage-13 field only;
  bounds: first return 1..1000, period listing 5, the box [-8, 7]^2.
Mechanical listing (list_names.py, 20:21:40, list_names_output.txt):
- `own_eval.lean`: #eval: 23, example: 10, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (65): B, Bool, Cell, HalfEdge.cell, Int, K, K.all, L, L12, LatticeHalfEdge, List, List.range, Nat, Option, Rotor.right, Side, Side.east, Side.north, Side.south, Side.west, String, Symbol, SymbolField, V, _, axisEdge, blankCore, blankCoreTrace, blankLap10Trace.map, blankOne11, blankRing, blankStage11, blankStage11Trace, blankThree11, blankTwo11, c, cross, eval, hi, i, increment, itinerary, j, k, lo, m, midpoint, n, neighbour, none, p, p.cell, p.side, p0, parity, q, q.cell, r, rotorOf, s, some, tiling, x, y, σ
- `gate_proof.lean`: #eval: 0, example: 0, #print: 1, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '11'), ('lapIter', '12'), ('lapIter', '13'), ('visitedIter', '11'), ('visitedIter', '12'), ('visitedIter', '13')]; heads (105): AboveLine, AlternatingGraph.Connected.refl, Bool.eq_false_iff.mpr, Bool.or_eq_true, Cell, G, GammaCell, HalfEdge.cell, IsCornerCell, Lap, LatticeHalfEdge, List, List.count_eq_zero_of_not_mem, List.count_pos_iff, List.mem_append.mp, List.mem_append.mpr, List.mem_map.mp, List.mem_map.mpr, List.mem_range.mpr, List.range, MeetsLine, Nat.lt_irrefl, Or.inl, Or.inr, Side, Side.east, Side.north, Side.south, Side.west, Symbol, SymbolField, _, axioms, axisEdge, blank, blankCore, blankCore.count, blankCoreTrace, blankLap10Trace.map, blankOne11, blankRing, blankStage11, blankStage11Trace.map, blankThree11, blankTwo11, by_cases, congrArg, cross, decide_eq_false, decide_eq_true, decide_eq_true_iff, emptyVisited, exists_lap_of_first_return, gammaCell_iff, h, h', h0, h1, h12, h13, h2, h3, hO, hT, hV, hcells, hi, hl, hm, ho, hq, hw, hx, i, i.isLt, i.val, increment, isCornerCell_iff_pairs, ite_eq_left, ite_eq_right, itinerary, lap, lap.length, lapIter, lapIter_eleven_blank, lapIter_succ', lapSymbols, lapVisited, midpoint, parity, print, q, r, r.cell, s, tiling, visitCount, visitCount_blankStage11, visitCount_eq_count_of_first_return, visitedIter, visitedIter_eleven_blank, visitedIter_succ', w, x, y
- `own_eval14.lean`: #eval: 8, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (45): B, Bool, Cell, HalfEdge.cell, Int, L, LatticeHalfEdge, List, List.range, Nat, Option, Rotor.right, Side.east, Side.north, Side.south, Side.west, SymbolField, _, axisEdge, blankCore, blankEast, blankEastTrace, c, cross, eval, hi, i, increment, itinerary, j, k, lo, m, n, none, p, p0, parity, q, rotorOf, some, tiling, x, y, σ

Phase A (all after my gate record; list_names.py 21:28:06, list_names_phaseA_output.txt): check_names.lean (#check
of the 52 names), aux_probe.lean (#check of the four auxiliaries), kernel_footprint_probe.lean (#print of the 52
names), the conformance file, the companions file and its tail probe, the 32 rejected-proof controls; also the
combined drafts AR1 and AR2 and the three tail probes, which are copies of the module texts (their names are those
of the modules, Section 5):
- `aux_probe.lean`: #eval: 0, example: 0, #print: 0, #check: 4; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (5): TurmiteLean.Parity.blankStage12._proof_1, TurmiteLean.Parity.blankStage12._proof_2, TurmiteLean.Parity.blankStage14._proof_1, TurmiteLean.Parity.blankStage14._proof_2, check
- `kernel_footprint_probe.lean`: #eval: 0, example: 0, #print: 52, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (54): TurmiteLean.Parity.allOddCornerFreeResidual_of_connected, TurmiteLean.Parity.blankOne12, TurmiteLean.Parity.blankResidualOccurrence_first_at_thirteen, TurmiteLean.Parity.blankResidualOccurrence_thirteen, TurmiteLean.Parity.blankResidualOccurrence_thirteen_iff, TurmiteLean.Parity.blankStage12, TurmiteLean.Parity.blankStage13, TurmiteLean.Parity.blankStage14, TurmiteLean.Parity.blankTwo12, TurmiteLean.Parity.exists_blankResidualOccurrence_thirteen, TurmiteLean.Parity.exists_lap_blankStage12, TurmiteLean.Parity.exists_lap_blankStage13, TurmiteLean.Parity.exists_lap_blankStage14, TurmiteLean.Parity.gammaCell_stage13_iff, TurmiteLean.Parity.gammaCell_stage14_iff, TurmiteLean.Parity.isCornerCell_stage13_iff, TurmiteLean.Parity.itinerary_blankStage12_trace, TurmiteLean.Parity.itinerary_blankStage13_trace, TurmiteLean.Parity.itinerary_blankStage14_trace, TurmiteLean.Parity.lapIter_fourteen_blank, TurmiteLean.Parity.lapIter_thirteen_blank, TurmiteLean.Parity.lapIter_twelve_blank, TurmiteLean.Parity.lapSymbols_blankStage11, TurmiteLean.Parity.lapSymbols_blankStage12, TurmiteLean.Parity.lapSymbols_blankStage13, TurmiteLean.Parity.stage13Candidate, TurmiteLean.Parity.stage13Corners, TurmiteLean.Parity.stage13Nearby, TurmiteLean.Parity.stage13Nearby_connected, TurmiteLean.Parity.stage13_candidate_above, TurmiteLean.Parity.stage13_candidate_cases, TurmiteLean.Parity.stage13_candidate_component, TurmiteLean.Parity.stage13_candidate_current_stage_conditions, TurmiteLean.Parity.stage13_candidate_no_corner, TurmiteLean.Parity.stage13_candidate_no_next_companion, TurmiteLean.Parity.stage13_candidate_not_meetsLine, TurmiteLean.Parity.stage13_candidate_odd, TurmiteLean.Parity.stage13_candidate_off_gamma, TurmiteLean.Parity.stage13_candidate_off_next_gamma, TurmiteLean.Parity.stage13_candidate_residual, TurmiteLean.Parity.stage13_candidate_stageAnchorFree, TurmiteLean.Parity.stage13_candidate_visited, TurmiteLean.Parity.stage13_odd_iff, TurmiteLean.Parity.stage13_odd_off_iff, TurmiteLean.Parity.stage13_residual_only_on_candidate_loop, TurmiteLean.Parity.stage14_no_attachment, TurmiteLean.Parity.stage14_no_companionCell, TurmiteLean.Parity.visitCount_blankStage12, TurmiteLean.Parity.visitCount_blankStage13, TurmiteLean.Parity.visitCount_blankStage14, TurmiteLean.Parity.visitedIter_thirteen_blank, TurmiteLean.Parity.visitedIter_twelve_blank, axioms, print
- `check_names.lean`: #eval: 0, example: 0, #print: 0, #check: 52; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (53): TurmiteLean.Parity.allOddCornerFreeResidual_of_connected, TurmiteLean.Parity.blankOne12, TurmiteLean.Parity.blankResidualOccurrence_first_at_thirteen, TurmiteLean.Parity.blankResidualOccurrence_thirteen, TurmiteLean.Parity.blankResidualOccurrence_thirteen_iff, TurmiteLean.Parity.blankStage12, TurmiteLean.Parity.blankStage13, TurmiteLean.Parity.blankStage14, TurmiteLean.Parity.blankTwo12, TurmiteLean.Parity.exists_blankResidualOccurrence_thirteen, TurmiteLean.Parity.exists_lap_blankStage12, TurmiteLean.Parity.exists_lap_blankStage13, TurmiteLean.Parity.exists_lap_blankStage14, TurmiteLean.Parity.gammaCell_stage13_iff, TurmiteLean.Parity.gammaCell_stage14_iff, TurmiteLean.Parity.isCornerCell_stage13_iff, TurmiteLean.Parity.itinerary_blankStage12_trace, TurmiteLean.Parity.itinerary_blankStage13_trace, TurmiteLean.Parity.itinerary_blankStage14_trace, TurmiteLean.Parity.lapIter_fourteen_blank, TurmiteLean.Parity.lapIter_thirteen_blank, TurmiteLean.Parity.lapIter_twelve_blank, TurmiteLean.Parity.lapSymbols_blankStage11, TurmiteLean.Parity.lapSymbols_blankStage12, TurmiteLean.Parity.lapSymbols_blankStage13, TurmiteLean.Parity.stage13Candidate, TurmiteLean.Parity.stage13Corners, TurmiteLean.Parity.stage13Nearby, TurmiteLean.Parity.stage13Nearby_connected, TurmiteLean.Parity.stage13_candidate_above, TurmiteLean.Parity.stage13_candidate_cases, TurmiteLean.Parity.stage13_candidate_component, TurmiteLean.Parity.stage13_candidate_current_stage_conditions, TurmiteLean.Parity.stage13_candidate_no_corner, TurmiteLean.Parity.stage13_candidate_no_next_companion, TurmiteLean.Parity.stage13_candidate_not_meetsLine, TurmiteLean.Parity.stage13_candidate_odd, TurmiteLean.Parity.stage13_candidate_off_gamma, TurmiteLean.Parity.stage13_candidate_off_next_gamma, TurmiteLean.Parity.stage13_candidate_residual, TurmiteLean.Parity.stage13_candidate_stageAnchorFree, TurmiteLean.Parity.stage13_candidate_visited, TurmiteLean.Parity.stage13_odd_iff, TurmiteLean.Parity.stage13_odd_off_iff, TurmiteLean.Parity.stage13_residual_only_on_candidate_loop, TurmiteLean.Parity.stage14_no_attachment, TurmiteLean.Parity.stage14_no_companionCell, TurmiteLean.Parity.visitCount_blankStage12, TurmiteLean.Parity.visitCount_blankStage13, TurmiteLean.Parity.visitCount_blankStage14, TurmiteLean.Parity.visitedIter_thirteen_blank, TurmiteLean.Parity.visitedIter_twelve_blank, check
- `conf/statement_conformance.lean`: #eval: 0, example: 52, #print: 0, #check: 52; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('BlankResidualOccurrence', '13'), ('lapIter', '12'), ('lapIter', '13'), ('lapIter', '14'), ('visitedIter', '12'), ('visitedIter', '13')]; heads (104): AboveLine, AllOddCornerFreeResidual, AttachedAt, BlankResidualOccurrence, Bool, Cell, CompanionCell, GammaCell, HalfEdge.cell, IsCornerCell, Lap, LatticeHalfEdge, List, List.range, MeetsLine, Nat, Side, Side.south, StageAnchorFree, SymbolField, V, allOddCornerFreeResidual_of_connected, axisEdge, blank, blankCore, blankCoreTrace, blankEast, blankEastTrace, blankLap10Trace.map, blankOne12, blankResidualOccurrence_first_at_thirteen, blankResidualOccurrence_thirteen, blankResidualOccurrence_thirteen_iff, blankRing, blankStage11, blankStage12, blankStage13, blankStage14, blankTwo12, check, cross, emptyVisited, exists_blankResidualOccurrence_thirteen, exists_lap_blankStage12, exists_lap_blankStage13, exists_lap_blankStage14, gammaCell_stage13_iff, gammaCell_stage14_iff, isCornerCell_stage13_iff, itinerary, itinerary_blankStage12_trace, itinerary_blankStage13_trace, itinerary_blankStage14_trace, lap, lap.length, lapIter, lapIter_fourteen_blank, lapIter_thirteen_blank, lapIter_twelve_blank, lapSymbols, lapSymbols_blankStage11, lapSymbols_blankStage12, lapSymbols_blankStage13, loopHalfEdges, p, parity, q, q.cell, r, s, stage13Candidate, stage13Corners, stage13Nearby, stage13Nearby_connected, stage13_candidate_above, stage13_candidate_cases, stage13_candidate_component, stage13_candidate_current_stage_conditions, stage13_candidate_no_corner, stage13_candidate_no_next_companion, stage13_candidate_not_meetsLine, stage13_candidate_odd, stage13_candidate_off_gamma, stage13_candidate_off_next_gamma, stage13_candidate_residual, stage13_candidate_stageAnchorFree, stage13_candidate_visited, stage13_odd_iff, stage13_odd_off_iff, stage13_residual_only_on_candidate_loop, stage14_no_attachment, stage14_no_companionCell, tiling, u, visitCount, visitCount_blankStage12, visitCount_blankStage13, visitCount_blankStage14, visitedIter, visitedIter_thirteen_blank, visitedIter_twelve_blank, w, x, σ
- `conf/negative_controls_companions.lean`: #eval: 0, example: 31, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('BlankResidualOccurrence', '13'), ('lapIter', '12'), ('lapIter', '13'), ('lapIter', '14'), ('visitedIter', '13')]; heads (93): AllOddCornerFreeResidual, AttachedAt, BlankResidualOccurrence, Cell, CompanionCell, GammaCell, IsCornerCell, Lap, LatticeHalfEdge, List.range, MeetsLine, Nat, OnMirrorLine, Or.inr, Side, Side.north, Side.south, _, absurd, axisEdge, blank, blankCore, blankCoreTrace, blankEast, blankEastTrace, blankOne12, blankResidualOccurrence_thirteen, blankResidualOccurrence_thirteen_iff, blankRing, blankStage11, blankStage12, blankStage13, blankStage14, c0, c1, c2, congrFun, emptyVisited, gammaCell_stage13_iff, gammaCell_stage14_iff, h, h.elim, h0, h1, h2, hc, hl, hlen, hq, isCornerCell_stage13_iff, itinerary, key, lap, lap.length, lap.minimal, lapIter, lapIter_fourteen_blank.symm.trans, lapIter_thirteen_blank, lapIter_thirteen_blank.symm.trans, lapIter_twelve_blank.symm.trans, lapSymbols, lapSymbols_blankStage11.symm.trans, lapSymbols_blankStage12.symm.trans, lapSymbols_blankStage13.symm.trans, loopHalfEdges, midpoint, p, parity, q, q.cell, r, r.cell, s, stage13Candidate, stage13Corners, stage13Nearby, stage13_candidate_no_corner, stage13_candidate_not_meetsLine, stage13_candidate_odd, stage13_candidate_off_next_gamma, stage13_candidate_residual, stage13_odd_iff, stage14_no_attachment, stage14_no_companionCell, tiling, u, visitCount, visitCount_blankStage12, visitCount_blankStage14, visitedIter, visitedIter_thirteen_blank, w, x
- `dry_conf/companions_tailprobe.lean`: #eval: 0, example: 32, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('BlankResidualOccurrence', '13'), ('lapIter', '12'), ('lapIter', '13'), ('lapIter', '14'), ('visitedIter', '13')]; heads (93): AllOddCornerFreeResidual, AttachedAt, BlankResidualOccurrence, Cell, CompanionCell, GammaCell, IsCornerCell, Lap, LatticeHalfEdge, List.range, MeetsLine, Nat, OnMirrorLine, Or.inr, Side, Side.north, Side.south, _, absurd, axisEdge, blank, blankCore, blankCoreTrace, blankEast, blankEastTrace, blankOne12, blankResidualOccurrence_thirteen, blankResidualOccurrence_thirteen_iff, blankRing, blankStage11, blankStage12, blankStage13, blankStage14, c0, c1, c2, congrFun, emptyVisited, gammaCell_stage13_iff, gammaCell_stage14_iff, h, h.elim, h0, h1, h2, hc, hl, hlen, hq, isCornerCell_stage13_iff, itinerary, key, lap, lap.length, lap.minimal, lapIter, lapIter_fourteen_blank.symm.trans, lapIter_thirteen_blank, lapIter_thirteen_blank.symm.trans, lapIter_twelve_blank.symm.trans, lapSymbols, lapSymbols_blankStage11.symm.trans, lapSymbols_blankStage12.symm.trans, lapSymbols_blankStage13.symm.trans, loopHalfEdges, midpoint, p, parity, q, q.cell, r, r.cell, s, stage13Candidate, stage13Corners, stage13Nearby, stage13_candidate_no_corner, stage13_candidate_not_meetsLine, stage13_candidate_odd, stage13_candidate_off_next_gamma, stage13_candidate_residual, stage13_odd_iff, stage14_no_attachment, stage14_no_companionCell, tiling, u, visitCount, visitCount_blankStage12, visitCount_blankStage14, visitedIter, visitedIter_thirteen_blank, w, x
- `conf/neg/K01.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('BlankResidualOccurrence', '13')]; heads (5): BlankResidualOccurrence, axisEdge, blankResidualOccurrence_thirteen, diagnostics, diagnostics.threshold
- `conf/neg/K02.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('BlankResidualOccurrence', '13')]; heads (7): BlankResidualOccurrence, LatticeHalfEdge, blankResidualOccurrence_thirteen_iff, diagnostics, diagnostics.threshold, loopHalfEdges, p
- `conf/neg/K03.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '12')]; heads (6): blank, blankStage11, diagnostics, diagnostics.threshold, lapIter, lapIter_twelve_blank
- `conf/neg/K04.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (6): blank, blankStage12, diagnostics, diagnostics.threshold, lapIter, lapIter_thirteen_blank
- `conf/neg/K05.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '14')]; heads (6): blank, blankStage13, diagnostics, diagnostics.threshold, lapIter, lapIter_fourteen_blank
- `conf/neg/K06.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('visitedIter', '13')]; heads (10): Cell, blank, blankCore, blankRing, diagnostics, diagnostics.threshold, emptyVisited, visitedIter, visitedIter_thirteen_blank, x
- `conf/neg/K07.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (9): Cell, blank, blankCore, diagnostics, diagnostics.threshold, lapIter, parity, stage13_odd_iff, x
- `conf/neg/K08.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (9): Cell, GammaCell, blank, blankEast, diagnostics, diagnostics.threshold, gammaCell_stage13_iff, lapIter, x
- `conf/neg/K09.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '14')]; heads (9): Cell, GammaCell, blank, blankCore, diagnostics, diagnostics.threshold, gammaCell_stage14_iff, lapIter, x
- `conf/neg/K10.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (10): Cell, GammaCell, blank, blankCore, diagnostics, diagnostics.threshold, lapIter, parity, stage13_odd_off_iff, x
- `conf/neg/K11.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('visitedIter', '13')]; heads (10): Cell, IsCornerCell, blank, blankCore, diagnostics, diagnostics.threshold, emptyVisited, isCornerCell_stage13_iff, visitedIter, x
- `conf/neg/K12.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (10): LatticeHalfEdge, blank, diagnostics, diagnostics.threshold, lapIter, loopHalfEdges, q, stage13Candidate, stage13_candidate_component, tiling
- `conf/neg/K13.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (8): MeetsLine, blank, diagnostics, diagnostics.threshold, lapIter, stage13Candidate, stage13_candidate_not_meetsLine, tiling
- `conf/neg/K14.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (10): LatticeHalfEdge, OnMirrorLine, blank, diagnostics, diagnostics.threshold, lapIter, q, stage13Candidate, stage13_candidate_above, tiling
- `conf/neg/K15.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (10): LatticeHalfEdge, OnMirrorLine, blank, diagnostics, diagnostics.threshold, lapIter, q, stage13Candidate, stage13_candidate_above, tiling
- `conf/neg/K16.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (12): Cell, Side, blank, diagnostics, diagnostics.threshold, lapIter, parity, s, stage13Candidate, stage13_candidate_odd, tiling, w
- `conf/neg/K17.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13'), ('visitedIter', '13')]; heads (14): Cell, IsCornerCell, Side, blank, diagnostics, diagnostics.threshold, emptyVisited, lapIter, s, stage13Candidate, stage13_candidate_no_corner, tiling, visitedIter, w
- `conf/neg/K18.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13'), ('visitedIter', '13')]; heads (11): AllOddCornerFreeResidual, LatticeHalfEdge, blank, diagnostics, diagnostics.threshold, emptyVisited, lapIter, loopHalfEdges, p, stage13_residual_only_on_candidate_loop, visitedIter
- `conf/neg/K19.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13'), ('visitedIter', '13')]; heads (20): Cell, GammaCell, IsCornerCell, LatticeHalfEdge, Side, blank, blankOne12, diagnostics, diagnostics.threshold, emptyVisited, lapIter, loopHalfEdges, parity, q, q.cell, s, stage13Nearby, stage13_candidate_cases, visitedIter, w
- `conf/neg/K20.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (8): Cell, blankCore, blankStage14, diagnostics, diagnostics.threshold, visitCount, visitCount_blankStage14, x
- `conf/neg/K21.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (8): List.range, axisEdge, blankCoreTrace, blankStage14, diagnostics, diagnostics.threshold, itinerary, itinerary_blankStage14_trace
- `conf/neg/K22.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '14')]; heads (10): AttachedAt, Cell, Side, blank, diagnostics, diagnostics.threshold, lapIter, stage14_no_attachment, u, x
- `conf/neg/K23.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '14')]; heads (8): Cell, CompanionCell, blank, diagnostics, diagnostics.threshold, lapIter, stage14_no_companionCell, w
- `conf/neg/K24.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (13): Cell, GammaCell, Side, blank, diagnostics, diagnostics.threshold, lapIter, lapSymbols, s, stage13Candidate, stage13_candidate_off_next_gamma, tiling, w
- `conf/neg/K25.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('BlankResidualOccurrence', '13')]; heads (8): BlankResidualOccurrence, LatticeHalfEdge, Nat, blankResidualOccurrence_first_at_thirteen, diagnostics, diagnostics.threshold, p, r
- `conf/neg/K26.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('BlankResidualOccurrence', '13')]; heads (8): BlankResidualOccurrence, LatticeHalfEdge, Nat, blankResidualOccurrence_first_at_thirteen, diagnostics, diagnostics.threshold, p, r
- `conf/neg/K27.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (8): List.range, axisEdge, blankEastTrace, blankStage13, diagnostics, diagnostics.threshold, itinerary, itinerary_blankStage13_trace
- `conf/neg/K28.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (8): Cell, blankEast, blankStage12, diagnostics, diagnostics.threshold, visitCount, visitCount_blankStage12, x
- `conf/neg/K29.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (5): blankStage12, diagnostics, diagnostics.threshold, lapSymbols, lapSymbols_blankStage12
- `conf/neg/K30.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (5): blankStage13, diagnostics, diagnostics.threshold, lapSymbols, lapSymbols_blankStage13
- `conf/neg/K31.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (5): blankStage11, diagnostics, diagnostics.threshold, lapSymbols, lapSymbols_blankStage11
- `conf/neg/K32.lean`: #eval: 0, example: 1, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (7): Lap, blankStage13, diagnostics, diagnostics.threshold, exists_lap_blankStage13, lap, lap.length

Correction round A2 (after my gate record): the 44 diagnostics copies A/diag/diag_S1.lean ... diag_S44.lean
(elab_diag.py gen, 22:56:49 GMT; each holds the five header lines `import TurmiteLean.Parity.All`, the two
diagnostics options, `namespace S13Diag` and `open TurmiteLean TurmiteLean.Parity Classical`, then ONE placed theorem
verbatim -- a contiguous slice of its module, asserted by the script -- and `end S13Diag`), compiled alone
22:57:10-22:57:32 GMT, each exit 0 with no error or warning line; outputs A/diag/diag_S<n>_output.txt; table
elaboration_diagnostics.txt. Mechanical listing (list_names.py, 23:03:26, list_names_diag_output.txt):
- `diag/diag_S1.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (30): Cell, HalfEdge.cell, List.count_eq_zero_of_not_mem, Symbol, blankOne11, blankOne12, blankStage11, blankStage11Trace.map, blankStage12, blankThree11, blankTwo11, blankTwo12, by_cases, diagnostics, diagnostics.threshold, h, h1, h2, h3, hO, hT, hx, increment, ite_eq_left, ite_eq_right, lapSymbols, visitCount, visitCount_blankStage11, x, y
- `diag/diag_S2.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '12')]; heads (10): blank, blankStage12, congrArg, diagnostics, diagnostics.threshold, lapIter, lapIter_eleven_blank, lapIter_succ', lapSymbols, lapSymbols_blankStage11
- `diag/diag_S3.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (7): List.range, axisEdge, blankCoreTrace, blankStage12, diagnostics, diagnostics.threshold, itinerary
- `diag/diag_S4.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (8): Lap, _, blankStage12, diagnostics, diagnostics.threshold, exists_lap_of_first_return, lap, lap.length
- `diag/diag_S5.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (17): Cell, HalfEdge.cell, List.count_eq_zero_of_not_mem, blankCore, blankCoreTrace.map, blankStage12, by_cases, diagnostics, diagnostics.threshold, h, hc, ite_eq_left, ite_eq_right, visitCount, visitCount_eq_count_of_first_return, x, y
- `diag/diag_S6.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (24): Cell, Symbol, _, add_increment_zero, blankCore, blankOne12, blankStage12, blankStage13, blankTwo12, by_cases, diagnostics, diagnostics.threshold, h, hO, hT, hc, increment, ite_eq_left, ite_eq_right, lapSymbols, visitCount, visitCount_blankStage12, x, y
- `diag/diag_S7.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (10): blank, blankStage13, congrArg, diagnostics, diagnostics.threshold, lapIter, lapIter_succ', lapIter_twelve_blank, lapSymbols, lapSymbols_blankStage12
- `diag/diag_S8.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (7): List.range, axisEdge, blankCoreTrace, blankStage13, diagnostics, diagnostics.threshold, itinerary
- `diag/diag_S9.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (8): Lap, _, blankStage13, diagnostics, diagnostics.threshold, exists_lap_of_first_return, lap, lap.length
- `diag/diag_S10.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (17): Cell, HalfEdge.cell, List.count_eq_zero_of_not_mem, blankCore, blankCoreTrace.map, blankStage13, by_cases, diagnostics, diagnostics.threshold, h, hc, ite_eq_left, ite_eq_right, visitCount, visitCount_eq_count_of_first_return, x, y
- `diag/diag_S11.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '11'), ('visitedIter', '11'), ('visitedIter', '12')]; heads (26): Bool.or_eq_true, Cell, HalfEdge.cell, List.count_pos_iff, Or.inl, blank, blankCore, blankLap10Trace.map, blankRing, blankStage11Trace.map, decide_eq_true_iff, diagnostics, diagnostics.threshold, emptyVisited, h, h12, lapIter, lapIter_eleven_blank, lapVisited, visitCount, visitCount_blankStage11, visitedIter, visitedIter_eleven_blank, visitedIter_succ', x, y
- `diag/diag_S12.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '12'), ('visitedIter', '12'), ('visitedIter', '13')]; heads (28): Bool.or_eq_true, Cell, HalfEdge.cell, Nat.lt_irrefl, Or.inl, absurd, blank, blankCore, blankLap10Trace.map, blankRing, by_cases, decide_eq_true_iff, diagnostics, diagnostics.threshold, emptyVisited, h, h13, hc, ite_eq_right, lapIter, lapIter_twelve_blank, lapVisited, visitCount, visitCount_blankStage12, visitedIter, visitedIter_succ', visitedIter_twelve_blank, x
- `diag/diag_S13.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (25): Cell, Or.inl, Or.inr, _, absurd, blank, blankCore, blankOne12, blankTwo12, by_cases, diagnostics, diagnostics.threshold, h, h', h.elim, hO, hT, hc, ite_eq_left, ite_eq_right, lapIter, lapIter_thirteen_blank, parity, x, y
- `diag/diag_S14.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (20): Cell, GammaCell, Nat.lt_irrefl, Nat.one_pos, _, absurd, blank, blankCore, by_cases, diagnostics, diagnostics.threshold, gammaCell_iff, h, hc, ite_eq_left, ite_eq_right, lapIter, lapIter_thirteen_blank, visitCount_blankStage13, x
- `diag/diag_S15.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (20): Cell, GammaCell, Or.inr, absurd, blank, blankCore, blankOne12, diagnostics, diagnostics.threshold, gammaCell_stage13_iff, h, hO, hc, hodd, hoff, lapIter, parity, stage13_odd_iff, x, y
- `diag/diag_S16.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('visitedIter', '13')]; heads (29): Bool.eq_false_iff.mpr, Cell, HalfEdge.cell, IsCornerCell, absurd, blank, blankCore, blankLap10Trace.map, blankRing, by_cases, decide_eq_false, decide_eq_true, diagnostics, diagnostics.threshold, emptyVisited, h, h', h1, hV, hc, hr, hx, isCornerCell_iff_pairs, of_decide_eq_true, stage13Corners, visitedIter, visitedIter_thirteen_blank, x, y
- `diag/diag_S17.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (31): AlternatingGraph.Connected.refl, G, LatticeHalfEdge, List.mem_append.mp, List.mem_append.mpr, List.mem_map.mp, List.mem_map.mpr, List.mem_range.mpr, List.range, Or.inl, Or.inr, _, blank, blankStage13, cross, diagnostics, diagnostics.threshold, h, hL, hi, ho, hq, i, i.isLt, i.val, lapIter, lapIter_thirteen_blank, loopHalfEdges, q, stage13Candidate, tiling
- `diag/diag_S18.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13'), ('visitedIter', '13')]; heads (23): Cell, HalfEdge.cell, LatticeHalfEdge, Side, blank, blankCore, blankLap10Trace.map, blankRing, diagnostics, diagnostics.threshold, emptyVisited, h, lapIter, loopHalfEdges, r, r.cell, s, stage13Candidate, stage13_candidate_component, tiling, visitedIter, visitedIter_thirteen_blank, w
- `diag/diag_S19.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (19): Cell, GammaCell, LatticeHalfEdge, Side, blank, blankCore, diagnostics, diagnostics.threshold, gammaCell_stage13_iff, h, lapIter, loopHalfEdges, r, r.cell, s, stage13Candidate, stage13_candidate_component, tiling, w
- `diag/diag_S20.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (16): LatticeHalfEdge, MeetsLine, blank, diagnostics, diagnostics.threshold, hl, hm, hq, lapIter, loopHalfEdges, midpoint, q, r, stage13Candidate, stage13_candidate_component, tiling
- `diag/diag_S21.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (14): AboveLine, LatticeHalfEdge, blank, diagnostics, diagnostics.threshold, hq, lapIter, loopHalfEdges, q, r, r.cell, stage13Candidate, stage13_candidate_component, tiling
- `diag/diag_S22.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (20): Cell, LatticeHalfEdge, Or.inr, Side, blank, blankOne12, diagnostics, diagnostics.threshold, h, lapIter, loopHalfEdges, parity, r, r.cell, s, stage13Candidate, stage13_candidate_component, stage13_odd_iff, tiling, w
- `diag/diag_S23.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13'), ('visitedIter', '13')]; heads (21): Cell, IsCornerCell, LatticeHalfEdge, Side, blank, diagnostics, diagnostics.threshold, emptyVisited, h, isCornerCell_stage13_iff, lapIter, loopHalfEdges, r, r.cell, s, stage13Candidate, stage13Corners, stage13_candidate_component, tiling, visitedIter, w
- `diag/diag_S24.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13'), ('visitedIter', '13')]; heads (26): AboveLine, Cell, GammaCell, IsCornerCell, LatticeHalfEdge, MeetsLine, Side, blank, diagnostics, diagnostics.threshold, emptyVisited, h, lapIter, parity, q, s, stage13Candidate, stage13_candidate_above, stage13_candidate_no_corner, stage13_candidate_not_meetsLine, stage13_candidate_odd, stage13_candidate_off_gamma, stage13_candidate_visited, tiling, visitedIter, w
- `diag/diag_S25.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (27): AllOddCornerFreeResidual, Bool, Cell, LatticeHalfEdge, SymbolField, V, _, diagnostics, diagnostics.threshold, h, hA, hC, hK, hL, hO, hm, hpq, hr, hw, meetsLine_iff_of_connected, p, q, r, s, tiling, w, σ
- `diag/diag_S26.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13')]; heads (28): AlternatingGraph.Connected.refl, G, LatticeHalfEdge, List.mem_cons.mp, List.mem_singleton.mp, blank, blankStage13, cross, diagnostics, diagnostics.threshold, e0, e1, e2, h0, h1, h2, h3, hq, hq', hq1, hq2, hq3, lapIter, lapIter_thirteen_blank, p, q, stage13Nearby, tiling
- `diag/diag_S27.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13'), ('visitedIter', '13')]; heads (41): Cell, GammaCell, IsCornerCell, LatticeHalfEdge, Or.inl, Or.inr, Side, Side.east, Side.north, Side.south, Side.west, _, blank, blankCore, blankOne12, blankStage13, diagnostics, diagnostics.threshold, emptyVisited, gammaCell_stage13_iff, h, h0, h1, h2, hc, hq, hw, isCornerCell_stage13_iff, key, lapIter, lapIter_thirteen_blank, loopHalfEdges, parity, q, q.cell, s, stage13Corners, stage13Nearby, visitedIter, w, y
- `diag/diag_S28.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13'), ('visitedIter', '13')]; heads (40): AllOddCornerFreeResidual, Int.not_le.mpr, LatticeHalfEdge, _, absurd, allOddCornerFreeResidual_own_cell, blank, blankOne12, diagnostics, diagnostics.threshold, emptyVisited, h, h0, h0.symm.trans, h1, h2, hA, hC, hK, hO, hb, hc, hl, hodd, hoff, hpq, hq, hw, lapIter, loopHalfEdges, p, p.cell, p.side, q, q.cell, q.side, stage13Nearby_connected, stage13_candidate_cases, stage13_odd_off_iff, visitedIter
- `diag/diag_S29.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (19): Symbol, _, add_increment_zero, blankCore, blankOne12, blankStage13, blankStage14, blankTwo12, by_cases, diagnostics, diagnostics.threshold, hc, increment, ite_eq_left, ite_eq_right, lapSymbols, visitCount, visitCount_blankStage13, x
- `diag/diag_S30.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '14')]; heads (10): blank, blankStage14, congrArg, diagnostics, diagnostics.threshold, lapIter, lapIter_succ', lapIter_thirteen_blank, lapSymbols, lapSymbols_blankStage13
- `diag/diag_S31.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (7): List.range, axisEdge, blankEastTrace, blankStage14, diagnostics, diagnostics.threshold, itinerary
- `diag/diag_S32.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (8): Lap, _, blankStage14, diagnostics, diagnostics.threshold, exists_lap_of_first_return, lap, lap.length
- `diag/diag_S33.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: []; heads (17): Cell, HalfEdge.cell, List.count_eq_zero_of_not_mem, blankEast, blankEastTrace.map, blankStage14, by_cases, diagnostics, diagnostics.threshold, h, he, ite_eq_left, ite_eq_right, visitCount, visitCount_eq_count_of_first_return, x, y
- `diag/diag_S34.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '14')]; heads (20): Cell, GammaCell, Nat.lt_irrefl, Nat.one_pos, _, absurd, blank, blankEast, by_cases, diagnostics, diagnostics.threshold, gammaCell_iff, h, he, ite_eq_left, ite_eq_right, lapIter, lapIter_fourteen_blank, visitCount_blankStage14, x
- `diag/diag_S35.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '14')]; heads (26): AttachedAt, Cell, Side, _, absurd, blank, blankEast, blankStage14, by_cases, diagnostics, diagnostics.threshold, exchanged_iff, h, h2, he, hex, hp, hv, ite_eq_right, lapIter, lapIter_fourteen_blank, parity, u, visitCount_blankStage14, x, y
- `diag/diag_S36.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '14')]; heads (13): Cell, CompanionCell, _, blank, diagnostics, diagnostics.threshold, h, ha, lapIter, stage14_no_attachment, u, w, x
- `diag/diag_S37.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13'), ('lapIter', '14')]; heads (22): Cell, GammaCell, LatticeHalfEdge, Side, blank, blankEast, diagnostics, diagnostics.threshold, gammaCell_stage14_iff, h, h14, lapIter, lapIter_succ', lapSymbols, loopHalfEdges, r, r.cell, s, stage13Candidate, stage13_candidate_component, tiling, w
- `diag/diag_S38.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13'), ('lapIter', '14')]; heads (16): Cell, CompanionCell, Side, _, blank, diagnostics, diagnostics.threshold, h14, lapIter, lapIter_succ', lapSymbols, s, stage13Candidate, stage14_no_companionCell, tiling, w
- `diag/diag_S39.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13'), ('visitedIter', '13')]; heads (15): StageAnchorFree, blank, diagnostics, diagnostics.threshold, emptyVisited, h, lapIter, s, stage13Candidate, stage13_candidate_no_next_companion, stage13_candidate_off_gamma, stage13_candidate_off_next_gamma, stage13_candidate_visited, visitedIter, w
- `diag/diag_S40.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('lapIter', '13'), ('visitedIter', '13')]; heads (13): AllOddCornerFreeResidual, blank, diagnostics, diagnostics.threshold, emptyVisited, lapIter, stage13Candidate, stage13_candidate_above, stage13_candidate_no_corner, stage13_candidate_not_meetsLine, stage13_candidate_odd, stage13_candidate_stageAnchorFree, visitedIter
- `diag/diag_S41.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('BlankResidualOccurrence', '13')]; heads (5): BlankResidualOccurrence, diagnostics, diagnostics.threshold, stage13Candidate, stage13_candidate_residual
- `diag/diag_S42.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('BlankResidualOccurrence', '13')]; heads (7): BlankResidualOccurrence, LatticeHalfEdge, blankResidualOccurrence_thirteen, diagnostics, diagnostics.threshold, p, stage13Candidate
- `diag/diag_S43.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('BlankResidualOccurrence', '13')]; heads (14): BlankResidualOccurrence, LatticeHalfEdge, _, allOddCornerFreeResidual_of_connected, diagnostics, diagnostics.threshold, h, hp, loopHalfEdges, p, stage13Candidate, stage13_candidate_component, stage13_candidate_residual, stage13_residual_only_on_candidate_loop
- `diag/diag_S44.lean`: #eval: 0, example: 0, #print: 0, #check: 0; stage numerals after lapIter/visitedIter/BlankResidualOccurrence: [('BlankResidualOccurrence', '13')]; heads (9): BlankResidualOccurrence, LatticeHalfEdge, Nat, blankResidualOccurrence_lower_bound_thirteen, diagnostics, diagnostics.threshold, exists_blankResidualOccurrence_thirteen, p, r

## 9. Classes of file that a name scan of mine does not vouch for

- The generated `#check` listing: scripts/parity/TheoremStatements.lean (regenerated by the verifier) and its dry
  copy A/dry/TheoremStatements.lean -- one `#check` line for every declaration of every Parity module, the closed
  modules included; what those declarations name was not inspected. The same holds for the verifier's
  theorem_statements.txt and kernel audit, and for their dry copies.
- The scope-control TEXT copies (A/dry_scope_nc, A/scope_nc_final): NC1 and NC6 name the stage numeral 15, NC8 names
  `lapSymbols blankStage14`, NC7 shifts the return index of K01 to 11 -- each by design, as TEXT only; none was
  compiled, elaborated or passed to lake or lean, and none has a name ending in `.lean`.

## 10. Negative controls and their classification

- Kind (i), the 32 rejected proofs K01-K32, each alone with the two diagnostics options: 32 TYPE MISMATCH, 0 TIMEOUT,
  0 OTHER ERROR; the classification, verbatim:

```
Classification of the 32 Lean-level rejected-proof controls K01-K32 (run_controls.py, python3 -I), each run ALONE
with `lake env lean` (the repository as the directory in effect) and the two diagnostics options before it.
Columns: control; result class; errors; exit; seconds; the watched declarations (StageAnchorFree, GammaCell,
CompanionCell, AttachedAt, Exchanged, lapSymbols, lapIter, visitedIter, lapVisited, visitCount, and also
AllOddCornerFreeResidual, BlankResidualOccurrence, OnCompanion) listed in the diagnostics, with their categories
("none" if none is listed); the status of the mutated statement (from the companion file).

K01  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: AllOddCornerFreeResidual [def_eq heuristic for solving `f a =?= f b`, reduction unfolded declarations]; BlankResidualOccurrence [def_eq heuristic for solving `f a =?= f b`, reduction unfolded declarations]; StageAnchorFree [def_eq heuristic for solving `f a =?= f b`, reduction unfolded declarations] | mutated statement: refuted (companion [K01] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 7; reduction unfolded reducible declarations: 4; type_class used instances: 20; def_eq heuristic for solving `f a =?= f b`: 4
      unfolded declarations (reduction / kernel), all listed: BlankResidualOccurrence ↦ 6, OfNat.ofNat ↦ 4, Configuration.CurveConnected ↦ 4, AllOddCornerFreeResidual ↦ 4, StageAnchorFree ↦ 4, axisEdge ↦ 2, stage13Candidate ↦ 2
      error: K01.lean:7:49: error: Type mismatch
K02  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K02] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 5; reduction unfolded reducible declarations: 7; type_class used instances: 25; def_eq heuristic for solving `f a =?= f b`: 1; kernel unfolded declarations: 2
      unfolded declarations (reduction / kernel), all listed: OfNat.ofNat ↦ 10, Neg.neg ↦ 9, loopHalfEdges ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, outParam ↦ 1, Cell ↦ 1
      error: K02.lean:7:93: error: Type mismatch
K03  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K03] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 13; reduction unfolded reducible declarations: 12; type_class used instances: 20; def_eq heuristic for solving `f a =?= f b`: 4
      unfolded declarations (reduction / kernel), all listed: BEq.beq ↦ 56, Prod.rec ↦ 56, List.elem ↦ 28, List.rec ↦ 28, decidable_of_decidable_of_iff ↦ 20, OfNat.ofNat ↦ 6, Int.rec ↦ 4, Nat.rec ↦ 4, Neg.neg ↦ 4, blankThree11 ↦ 4, blankTwo12 ↦ 4, blankStage11 ↦ 2, blankStage12 ↦ 2
      error: K03.lean:7:45: error: Type mismatch
K04  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K04] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 13; reduction unfolded reducible declarations: 12; type_class used instances: 20; def_eq heuristic for solving `f a =?= f b`: 2
      unfolded declarations (reduction / kernel), all listed: BEq.beq ↦ 56, Prod.rec ↦ 56, List.elem ↦ 28, List.rec ↦ 28, decidable_of_decidable_of_iff ↦ 20, OfNat.ofNat ↦ 5, Neg.neg ↦ 4, blankCore ↦ 4, blankTwo12 ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, blankStage12 ↦ 2, blankStage13 ↦ 2
      error: K04.lean:7:45: error: Type mismatch
K05  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K05] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 9; reduction unfolded reducible declarations: 11; type_class used instances: 20; def_eq heuristic for solving `f a =?= f b`: 3
      unfolded declarations (reduction / kernel), all listed: BEq.beq ↦ 56, Prod.rec ↦ 56, List.elem ↦ 28, List.rec ↦ 28, decidable_of_decidable_of_iff ↦ 20, OfNat.ofNat ↦ 16, blankCore ↦ 2, blankStage13 ↦ 2, blankStage14 ↦ 2
      error: K05.lean:7:45: error: Type mismatch
K06  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K06] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded reducible declarations: 6; type_class used instances: 22; kernel unfolded declarations: 1
      unfolded declarations (reduction / kernel), all listed: outParam ↦ 1
      error: K06.lean:7:100: error: Type mismatch
K07  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K07] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded reducible declarations: 7; type_class used instances: 25; kernel unfolded declarations: 9
      unfolded declarations (reduction / kernel), all listed: instOfNatNat ↦ 2, OfNat.ofNat ↦ 2, instAddNat ↦ 1, instHAdd ↦ 1, outParam ↦ 1, Add.add ↦ 1, HAdd.hAdd ↦ 1, Parity ↦ 1, SymbolField ↦ 1
      error: K07.lean:7:73: error: Type mismatch
K08  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K08] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 6; reduction unfolded reducible declarations: 8; type_class used instances: 22; kernel unfolded declarations: 1
      unfolded declarations (reduction / kernel), all listed: OfNat.ofNat ↦ 5, Neg.neg ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, blankCore ↦ 2, blankEast ↦ 2, outParam ↦ 1
      error: K08.lean:7:72: error: Type mismatch
K09  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K09] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 6; reduction unfolded reducible declarations: 8; type_class used instances: 22; kernel unfolded declarations: 1
      unfolded declarations (reduction / kernel), all listed: OfNat.ofNat ↦ 5, Neg.neg ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, blankCore ↦ 2, blankEast ↦ 2, outParam ↦ 1
      error: K09.lean:7:72: error: Type mismatch
K10  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K10] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 6; reduction unfolded reducible declarations: 9; type_class used instances: 25; kernel unfolded declarations: 9
      unfolded declarations (reduction / kernel), all listed: OfNat.ofNat ↦ 5, Neg.neg ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, blankCore ↦ 2, blankOne12 ↦ 2, instOfNatNat ↦ 2, OfNat.ofNat ↦ 2, instAddNat ↦ 1, instHAdd ↦ 1, outParam ↦ 1, Add.add ↦ 1, HAdd.hAdd ↦ 1, Parity ↦ 1, SymbolField ↦ 1
      error: K10.lean:7:110: error: Type mismatch
K11  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K11] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 6; reduction unfolded reducible declarations: 8; type_class used instances: 22; kernel unfolded declarations: 1
      unfolded declarations (reduction / kernel), all listed: OfNat.ofNat ↦ 5, Neg.neg ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, blankCore ↦ 2, stage13Corners ↦ 2, outParam ↦ 1
      error: K11.lean:7:92: error: Type mismatch
K12  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K12] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 6; reduction unfolded reducible declarations: 9; type_class used instances: 25; def_eq heuristic for solving `f a =?= f b`: 1; kernel unfolded declarations: 2
      unfolded declarations (reduction / kernel), all listed: OfNat.ofNat ↦ 10, Neg.neg ↦ 9, loopHalfEdges ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, Configuration ↦ 1, outParam ↦ 1, Cell ↦ 1
      error: K12.lean:7:126: error: Type mismatch
K13  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K13] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 2; reduction unfolded reducible declarations: 6; type_class used instances: 20
      unfolded declarations (reduction / kernel), all listed: MeetsLine ↦ 4, Configuration ↦ 1
      error: K13.lean:7:68: error: Type mismatch
K14  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K14] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 5; reduction unfolded reducible declarations: 6; type_class used instances: 21
      unfolded declarations (reduction / kernel), all listed: LE.le ↦ 5, Int.le ↦ 3, AboveLine ↦ 3, OnMirrorLine ↦ 2, Configuration ↦ 1
      error: K14.lean:7:115: error: Type mismatch
K15  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: TRUE (proved by its companion [K15]; the offered theorem is still not a proof of it)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 4; reduction unfolded reducible declarations: 6; type_class used instances: 21
      unfolded declarations (reduction / kernel), all listed: LE.le ↦ 5, Int.le ↦ 3, AboveLine ↦ 3, Configuration ↦ 1
      error: K15.lean:7:117: error: Type mismatch
K16  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K16] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 2; reduction unfolded reducible declarations: 7; type_class used instances: 24; def_eq heuristic for solving `f a =?= f b`: 1; kernel unfolded declarations: 9
      unfolded declarations (reduction / kernel), all listed: OfNat.ofNat ↦ 14, Configuration ↦ 1, instOfNatNat ↦ 2, OfNat.ofNat ↦ 2, instAddNat ↦ 1, instHAdd ↦ 1, Add.add ↦ 1, HAdd.hAdd ↦ 1, LatticeHalfEdge ↦ 1, Parity ↦ 1, SymbolField ↦ 1
      error: K16.lean:7:139: error: Type mismatch
K17  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K17] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 2; reduction unfolded reducible declarations: 6; type_class used instances: 21; kernel unfolded declarations: 1
      unfolded declarations (reduction / kernel), all listed: IsCornerCell ↦ 2, Configuration ↦ 1, LatticeHalfEdge ↦ 1
      error: K17.lean:7:158: error: Type mismatch
K18  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K18] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 5; reduction unfolded reducible declarations: 9; type_class used instances: 26; def_eq heuristic for solving `f a =?= f b`: 1; kernel unfolded declarations: 2
      unfolded declarations (reduction / kernel), all listed: OfNat.ofNat ↦ 10, Neg.neg ↦ 9, loopHalfEdges ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, outParam ↦ 1, Cell ↦ 1
      error: K18.lean:7:146: error: Type mismatch
K19  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K19] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded reducible declarations: 8; type_class used instances: 27; kernel unfolded declarations: 11
      unfolded declarations (reduction / kernel), all listed: instOfNatNat ↦ 2, OfNat.ofNat ↦ 2, instAddNat ↦ 1, instHAdd ↦ 1, outParam ↦ 1, Add.add ↦ 1, HAdd.hAdd ↦ 1, Cell ↦ 1, LatticeHalfEdge ↦ 1, Parity ↦ 1, SymbolField ↦ 1
      error: K19.lean:7:292: error: Type mismatch
K20  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K20] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 11; reduction unfolded reducible declarations: 14; type_class used instances: 34; def_eq heuristic for solving `f a =?= f b`: 4; kernel unfolded declarations: 2
      unfolded declarations (reduction / kernel), all listed: BEq.beq ↦ 56, Prod.rec ↦ 56, List.elem ↦ 28, List.rec ↦ 28, decidable_of_decidable_of_iff ↦ 20, OfNat.ofNat ↦ 5, Neg.neg ↦ 4, blankCore ↦ 4, blankEast ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, outParam ↦ 1, Cell ↦ 1
      error: K20.lean:7:84: error: Type mismatch
K21  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K21] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 9; reduction unfolded reducible declarations: 10; type_class used instances: 22; def_eq heuristic for solving `f a =?= f b`: 1; kernel unfolded declarations: 1
      unfolded declarations (reduction / kernel), all listed: Append.append ↦ 14, HAppend.hAppend ↦ 14, List.rec ↦ 8, OfNat.ofNat ↦ 5, Neg.neg ↦ 4, blankCoreTrace ↦ 3, blankEastTrace ↦ 3, Int.rec ↦ 2, Nat.rec ↦ 2, outParam ↦ 1
      error: K21.lean:7:88: error: Type mismatch
K22  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: AttachedAt [reduction unfolded declarations] | mutated statement: refuted (companion [K22] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 1; reduction unfolded reducible declarations: 5; type_class used instances: 21
      unfolded declarations (reduction / kernel), all listed: AttachedAt ↦ 2
      error: K22.lean:7:72: error: Type mismatch
K23  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: CompanionCell [reduction unfolded declarations] | mutated statement: refuted (companion [K23] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 1; reduction unfolded reducible declarations: 5; type_class used instances: 21
      unfolded declarations (reduction / kernel), all listed: CompanionCell ↦ 2
      error: K23.lean:7:60: error: Type mismatch
K24  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: GammaCell [reduction unfolded declarations] | mutated statement: refuted (companion [K24] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 2; reduction unfolded reducible declarations: 6; type_class used instances: 21; kernel unfolded declarations: 1
      unfolded declarations (reduction / kernel), all listed: GammaCell ↦ 2, Configuration ↦ 1, LatticeHalfEdge ↦ 1
      error: K24.lean:7:151: error: Type mismatch
K25  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K25] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 1; reduction unfolded reducible declarations: 3; type_class used instances: 22
      unfolded declarations (reduction / kernel), all listed: LE.le ↦ 14
      error: K25.lean:7:141: error: Type mismatch
K26  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: not known (no companion: an occurrence at a return later than 13 is not investigated in this milestone)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 2; reduction unfolded reducible declarations: 3; type_class used instances: 22
      unfolded declarations (reduction / kernel), all listed: LE.le ↦ 14, OfNat.ofNat ↦ 7
      error: K26.lean:7:141: error: Type mismatch
K27  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K27] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 9; reduction unfolded reducible declarations: 10; type_class used instances: 22; def_eq heuristic for solving `f a =?= f b`: 1; kernel unfolded declarations: 1
      unfolded declarations (reduction / kernel), all listed: Append.append ↦ 14, HAppend.hAppend ↦ 14, List.rec ↦ 8, OfNat.ofNat ↦ 5, Neg.neg ↦ 4, blankCoreTrace ↦ 3, blankEastTrace ↦ 3, Int.rec ↦ 2, Nat.rec ↦ 2, outParam ↦ 1
      error: K27.lean:7:88: error: Type mismatch
K28  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K28] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 11; reduction unfolded reducible declarations: 14; type_class used instances: 34; def_eq heuristic for solving `f a =?= f b`: 4; kernel unfolded declarations: 2
      unfolded declarations (reduction / kernel), all listed: BEq.beq ↦ 56, Prod.rec ↦ 56, List.elem ↦ 28, List.rec ↦ 28, decidable_of_decidable_of_iff ↦ 20, OfNat.ofNat ↦ 5, Neg.neg ↦ 4, blankCore ↦ 4, blankEast ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, outParam ↦ 1, Cell ↦ 1
      error: K28.lean:7:84: error: Type mismatch
K29  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K29] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 13; reduction unfolded reducible declarations: 12; type_class used instances: 19; def_eq heuristic for solving `f a =?= f b`: 2
      unfolded declarations (reduction / kernel), all listed: BEq.beq ↦ 56, Prod.rec ↦ 56, List.elem ↦ 28, List.rec ↦ 28, decidable_of_decidable_of_iff ↦ 20, OfNat.ofNat ↦ 5, Neg.neg ↦ 4, blankCore ↦ 4, blankTwo12 ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, blankStage12 ↦ 2, blankStage13 ↦ 2
      error: K29.lean:7:52: error: Type mismatch
K30  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K30] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 9; reduction unfolded reducible declarations: 11; type_class used instances: 19; def_eq heuristic for solving `f a =?= f b`: 3
      unfolded declarations (reduction / kernel), all listed: BEq.beq ↦ 56, Prod.rec ↦ 56, List.elem ↦ 28, List.rec ↦ 28, decidable_of_decidable_of_iff ↦ 20, OfNat.ofNat ↦ 16, blankCore ↦ 2, blankStage13 ↦ 2, blankStage14 ↦ 2
      error: K30.lean:7:52: error: Type mismatch
K31  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K31] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 13; reduction unfolded reducible declarations: 12; type_class used instances: 19; def_eq heuristic for solving `f a =?= f b`: 4
      unfolded declarations (reduction / kernel), all listed: BEq.beq ↦ 56, Prod.rec ↦ 56, List.elem ↦ 28, List.rec ↦ 28, decidable_of_decidable_of_iff ↦ 20, OfNat.ofNat ↦ 6, Int.rec ↦ 4, Nat.rec ↦ 4, Neg.neg ↦ 4, blankThree11 ↦ 4, blankTwo12 ↦ 4, blankStage11 ↦ 2, blankStage12 ↦ 2
      error: K31.lean:7:52: error: Type mismatch
K32  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K32] in negative_controls_companions)
      diagnostic categories (number of declarations listed): reduction unfolded reducible declarations: 5; type_class used instances: 21
      unfolded declarations (reduction / kernel), all listed: none
      error: K32.lean:7:55: error: Type mismatch

by class: {'TYPE MISMATCH': 32}
every control rejected with exactly one error: True
```

- Kind (ii), the companions (one file, 31 examples, exit 0, no output): 30 mutated statements refuted, K15's proved
  true, K26 has no companion (whether an occurrence exists at a return later than 13 is not known and is not
  investigated in this milestone).
- A rejected proof shows only that the offered theorem is not a proof of the mutated statement; a timeout would be
  evidence of nothing (none occurred).
- Scope-scan controls on TEXT copies (each must exit 1), verbatim:

```
ok   NC1  exit 1; PROBLEM lines: 2; the expected rule (b3) reported: True
      PROBLEM (b3) Stage13Lookahead: [('lapIter', 15)] [] [] []
      PROBLEM (c) source statements differ from the fixed blocks: ['lapIter_fourteen_blank']
ok   NC2  exit 1; PROBLEM lines: 1; the expected rule (b2) reported: True
      PROBLEM (b2) Stage13ResidualTarget: [] ['lapSymbols'] 0
ok   NC3  exit 1; PROBLEM lines: 2; the expected rule (c) printed: [S41] reported: True
      PROBLEM (c) printed: [S41] is BlankResidualOccurrence 13 stage13Candidate
      PROBLEM (d) printed statement of blankResidualOccurrence_thirteen differs from the conformance type
ok   NC4  exit 1; PROBLEM lines: 1; the expected rule (b2) reported: True
      PROBLEM (b2) Stage13ResidualTarget: [] [] 1
ok   NC5  exit 1; PROBLEM lines: 1; the expected rule (e) the proof of [S44] reported: True
      PROBLEM (e) the proof of [S44] blankResidualOccurrence_first_at_thirteen lacks ['blankResidualOccurrence_lower_bound_thirteen']
ok   NC6  exit 1; PROBLEM lines: 1; the expected rule (f) the control file NC6_K03.lean.txt reported: True
      PROBLEM (f) the control file NC6_K03.lean.txt: [('lapIter', 15)] [] [] ["K03 (from [S2]): ['15'] vs ['12']"] [] []
ok   NC7  exit 1; PROBLEM lines: 1; the expected rule (f) the control file NC7_K01.lean.txt reported: True
      PROBLEM (f) the control file NC7_K01.lean.txt: [] [] [] ["K01 (from [S41]): ['11'] vs ['13']"] [] []
ok   NC8  exit 1; PROBLEM lines: 2; the expected rule (b3) reported: True
      PROBLEM (b3) Stage13Lookahead: [] [] [] ['lapSymbols blankStage14']
      PROBLEM (b3) Stage13Lookahead: lapSymbols in a form not allowed: ['ve _hNC8 := lapSymbols blankStage14 obtain ⟨hv']
files opened:
  /Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/BlankStage1213.lean
  /Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/Stage13ResidualTarget.lean
  /Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/Stage13Lookahead.lean
  /Users/liamwelsh/Claude/turmite-lean/docs/m6_stage13_residual_components_evidence/theorem_statements.txt
  /private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13res/conf/neg/K03.lean
  /private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13res/conf/neg/K01.lean
scope-scan negative controls: 8 of 8 exited 1 with the expected rule
```

## 11. Which files each checking script opened (from the lists the scripts print)

- reconcile.py: my six Phase-0 files, the two sealed files, BlankEarlyStages.lean, BlankStage89.lean,
  BlankStage1011.lean, Stage3Components.lean (reconcile_output.txt).
- prechecks.py: the statements file, the three modules, PREV/theorem_statements.txt, the TurmiteLean sources met by
  the import closures, and 305 tracked Lean sources named by `git ls-files` with the six Replay modules and the two
  generated listings removed (prechecks_output.txt lists all 868 opens).
- evaluation_sites.py: the three modules. scope_scan.py: the statements file, the three modules, and when given the
  printed statements, the conformance output and the control files. scope_controls.py: the three modules, the
  printed statements, K03 and K01 (it runs scope_scan.py on its copies).
- inclusion_check.py: the prior and new theorem_statements.txt and kernel audits, the three modules.
- inventory.py: the 4,579 tracked files of the 93 directories under docs/ (hashed, not displayed; the other
  milestones' archives among them, as step 8 prescribes), the three baseline lists, scripts/verify_parity.sh. The
  `shasum -a 256 -c` checks of steps 8 and 11 read every file their lists name (hashed, not displayed): the 4,579
  archive files, the 5,182 tracked files of the repository (the closed modules among them) and the 1,514
  untracked ones. compose_inventory.py: the files it lists.
- rehearse.py: `rsync -a` of the repository working tree without .git, .lake, backups/ and docs/postrelease_* into
  A/replica -- rsync reads every file it copies, the closed modules and every docs/ archive among them (nothing
  displayed) --, then a hash of every file of the replica's docs/ (copies; contents not displayed), a NAME listing
  under the replica for its link check, and the two verify_parity.sh texts.
- The step-14 replica A/vsh_replica (a command, not a script): `rsync -a` of the repository working tree without
  .git, .lake, backups/, docs/postrelease_* and the two prescribed .lake excludes, then .lake/build (rsync reads
  every file it copies; nothing displayed); the root verify.sh then ran inside it.
- edit_verifier.py: scripts/verify_parity.sh (and `git ls-files` NAMES). gen_modules.py and make_conformance.py: the
  statements file (and the three templates). run_controls.py: control_status.json and the 32 control files (each
  passed to lean).
- list_names.py: the files given. citation_check.py: its document and the cited source files it lists (it lists
  file NAMES under TurmiteLean/ to find a cited file; no file is read for that listing).
- Written after this audit was first composed: print_principal.py (conf/statement_conformance.lean and its output)
  and stage_check.py (evidence_manifest.txt and the sources it names; after the copies also the evidence copies
  it names, and the NAMES in the evidence directory).
- The dry generator: every TurmiteLean/Parity/*.lean except All.lean, by the generator's design.
- Correction round A2: elab_diag.py gen read the three placed modules; elab_diag.py table read the 44 diagnostics
  sources and their 44 outputs in A/diag; list_names.py read the 44 sources; patch_a2_evaluation_sites.py and
  patch_a2_scope_audit.py read and rewrote evaluation_sites.py and make_scope_audit.py (each prints its list).
- This list covers the checking scripts kept as files; it does not cover my inline commands (python3 -I one-liners,
  sed and grep; not kept as files).

## 12. Closing sentences

No text of a new module forms a symbol, field, itinerary, visit count or visited set after lap 14: [S35] decides
the exchange-site predicate of the stage-14 field through the reviewed `exchanged_iff` (Lap.lean:153), from the
stage-14 visit counts and parities. In elaborating [S35] Lean unfolds the definition `Exchanged` (Lap.lean:92)
(`Exchanged ↦ 2` in its reduction list), whose body names the symbol after lap 14 at the variable cell, unevaluated:
no `lapSymbols`, `increment`, `visitCount` or `rotorOf` is listed for [S35]; `lapSymbols` and `increment` are
listed for [S1], [S6], [S29] only, and the kernel's list for [S35] holds no `Exchanged`. In scratch the agent
evaluated that criterion at the four cells of the stage-14 period and nowhere else, and once, in thought, formed
the symbol after lap 14 at those four cells. The prescribed
verifier run, the root `verify.sh` replica and the dry run of the statement listing and kernel audit re-check or
list every existing module; what the existing modules evaluate was not inspected for this statement.

Correction round A2: the first sentence above replaces "No new module of this milestone forms a symbol, field,
itinerary, visit count or visited set after lap 14", which the elaboration diagnostics of [S35] show to be
inexact (Section 7).

Files read by make_scope_audit.py: evaluation_sites.txt, list_names_output.txt, list_names_phaseA_output.txt, conf/neg_out/negative_controls_classification.txt, scope_scan_negative_controls.txt, elaboration_diagnostics.txt, list_names_diag_output.txt.
