# Scope audit of the m6-stage11-residual-components milestone (evidence file; the report only summarises it)

Written by the Claude Opus 5.5 subagent in Phase A by `make_scope_audit.py` (python3 -I) from the files named in each
section. Times GMT. Stage indices: σₖ = `lapIter k blank`, Vₖ = `visitedIter k blank emptyVisited`, Γₖ = the origin
curve of the frozen tiling of σₖ.

## 1. Which new stages were constructed

- Stage 10: lap 9 applied to the reviewed stage-9 field. [D1] `blankStage10`; [S1] `lapSymbols blankStage9 =
  blankStage10` (from the reviewed `visitCount_blankStage9`); [S2] `lapIter 10 blank = blankStage10` (the reviewed
  `lapIter_succ'` at 9 and `lapIter_nine_blank`).
- Stage 11: lap 10 applied to the stage-10 field. [D3]-[D6]; [S6] `lapSymbols blankStage10 = blankStage11` (from [S5],
  the visit counts of the complete lap 10); [S7] `lapIter 11 blank = blankStage11` (`lapIter_succ'` at 10).
- The visited sets: [S11] V₁₀ and [S12] V₁₁, through the reviewed `visitedIter_succ'` at 9 and at 10, from the reviewed
  `visitedIter_nine_blank` and the visit counts of laps 9 and 10 (not from the support of the symbols).
- The two new modules construct no stage beyond 11: in their code `lapSymbols` occurs 8 times, all in
  BlankStage1011.lean and all of the forms allowed by rule (b2) of the scope scan (the statements of [S1] and [S6], the
  two theorem names, and `congrArg lapSymbols` with `lapSymbols_blankStage9` / `lapSymbols_blankStage10` in the proofs
  of [S2] and [S7]); it is never applied to `blankStage11` or to `lapIter 11 blank`; `lapIter_succ'` and
  `visitedIter_succ'` occur with the indices 9 and 10 only; no numeral >= 12 follows `lapIter`, `visitedIter` or
  `BlankResidualOccurrence` (scope_scan_output.txt, rules (b1)-(b3)).

## 2. Which frozen curves were inspected

- Kernel-checked, in the modules: the frozen stage-10 origin curve as lap 10 (its complete first directed period of
  length 44: [D2], [S3], [S4], [S5]); the frozen stage-11 origin curve Γ₁₁ (period 20: [D7], [S8], [S9], [S10]; its
  cells [S14]); in the frozen stage-11 tiling, the three half-edges of [D9] `stage11Nearby` near each half-edge
  ([S16], for every half-edge, by the constructors of the alternating graph) and their symbols at the 64 candidate
  half-edges ([S17], closed `decide` facts over `blankOff11`, one per side).
- Reviewed and, in the modules, only cited: the frozen stage-9 traversal as lap 9 (`exists_lap_blankStage9`,
  `visitCount_blankStage9`); in scratch (own_eval.lean, section 6) the itinerary of `blankStage9` was also evaluated,
  for comparison.
- Scratch only (Phase 0, own_eval.lean; not kernel-checked): the frozen stage-10 and stage-11 itineraries; the Q-orbits
  of the 64 candidate half-edges and of their crossing partners in the frozen stage-11 tiling (18 four-arc loops); the
  other Q-orbit of the stage-11 origin component. Scratch after the build (nearby_eval.lean, round E-N): the three
  entries of the FIXED `stage11Nearby` at the 64 candidate half-edges in the frozen stage-11 tiling (positions of the
  first even entry), a description of the witnesses of [S17].

## 3. Whether the stage-12 gate was reached

- No. No candidate satisfies every stage-11 condition: by [S18] every half-edge whose own cell is odd and off Γ₁₁ is
  curve-connected, in the frozen stage-11 tiling, to a half-edge at a cell of even stage-11 symbol, so clause (d) of the
  target fails on every candidate component; [S19] and [S20] follow. Lap 11 is applied in neither new module
  (scope_scan_output.txt, rules (b1)-(b3)) nor in any of the 64 scratch Lean files scanned in section 7
  (scratch_scan_r2.txt: no stage index >= 12 in code, no lap or visited-set update of the stage-11 field), and none of
  them constructs a stage-12 object; the two lookahead conjuncts of `StageAnchorFree` are not checked—not needed for
  exclusion. The orchestrating session recorded the gate decision (continuation message, point 5).

## 4. What the established verifier re-checked

- V1, the single run of scripts/verify_parity.sh (2026-11-19 00:05:30..00:08:19, exit 0, PASS): `lake build`; `lake
  build TurmiteLean.Parity.All`; `lake env lean` on each of the 227 TurmiteLean/Parity/*.lean files (227 `Compiled`
  lines); the statement generator (6,445 signatures); KernelAudit.lean (11,183 records); the proof-source scan (229 Lean
  files); scripts/verify_preserved_milestones.py (548 / 1198); a final `lake build`. It re-checks the existing modules;
  what the existing modules evaluate was not inspected.
- The root scripts/verify.sh on the fresh scratch replica A/vsh_replica (X1, 2026-11-19 00:12:39..00:13:25, exit 0):
  the root library modules, the root statement listing, the root kernel audit, the proof-source scan and the
  preserved-milestone check; output identical to the preserved original (existing_verify_sh_comparison.txt).
- The dry run of step 9 (D1, D2): the statement generator run on a scratch COPY of TurmiteLean/Parity (A/dry, 227 files,
  the closed modules among them as copied files) wrote the listing A/dry/scripts/parity/TheoremStatements.lean, and Lean
  read that listing (importing the repository's own build); KernelAudit.lean was read from the repository; both
  outputs went into A and are byte-identical to the verifier run (cmp).

## 5. Evaluation sites of the two new modules (inserted verbatim from evaluation_sites.txt)

```
Evaluation-site listing of the m6-stage11-residual-components modules (by evaluation_sites.py, python3 -I;
reads the placed modules TurmiteLean/Parity/BlankStage1011.lean and Stage11ResidualTarget.lean only).

PART 1: every code line (outside comments and docstrings) containing decide, rfl, show, unfold, simp, set_option or subst.
  BlankStage1011.lean:70 [lapSymbols_blankStage9] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show blankStage9 x + increment (visitCount blankStage9 x) = blankStage10 x
  BlankStage1011.lean:72 [lapSymbols_blankStage9] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show (if x ∈ blankEast then (3 : Symbol) else if x ∈ blankCore then 2 else if x ∈ blankRing then 2 else 0) +
  BlankStage1011.lean:96 [exists_lap_blankStage10] set_option: `set_option maxRecDepth 4096 in` for the declaration that follows (the elaborator's evaluation of the closure decide needs the depth: round C1 without it failed there with "maximum recursion depth") | set_option maxRecDepth 4096 in
  BlankStage1011.lean:101 [visitCount_blankStage10] set_option: `set_option maxRecDepth 4096 in` for the declaration that follows (the elaborator's evaluation of the closure decide needs the depth: round C1 without it failed there with "maximum recursion depth") | set_option maxRecDepth 4096 in
  BlankStage1011.lean:113 [lapSymbols_blankStage10] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show blankStage10 x + increment (visitCount blankStage10 x) = blankStage11 x
  BlankStage1011.lean:131 [lapSymbols_blankStage10] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show (if x ∈ blankEast then (0 : Symbol) else if x ∈ blankCore then 2 else if x ∈ blankRing then 2 else 0) +
  BlankStage1011.lean:144 [exists_lap_blankStage11] set_option: `set_option maxRecDepth 4096 in` for the declaration that follows (the elaborator's evaluation of the closure decide needs the depth: round C1 without it failed there with "maximum recursion depth") | set_option maxRecDepth 4096 in
  BlankStage1011.lean:150 [visitCount_blankStage11] set_option: `set_option maxRecDepth 4096 in` for the declaration that follows (the elaborator's evaluation of the closure decide needs the depth: round C1 without it failed there with "maximum recursion depth") | set_option maxRecDepth 4096 in
  BlankStage1011.lean:165 [visitedIter_ten_blank] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show (visitedIter 9 blank emptyVisited x || decide (0 < visitCount (lapIter 9 blank) x)) = true ↔
  BlankStage1011.lean:183 [visitedIter_eleven_blank] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show (visitedIter 10 blank emptyVisited x || decide (0 < visitCount (lapIter 10 blank) x)) = true ↔
  BlankStage1011.lean:77 [lapSymbols_blankStage9] decide #1: (3 : Symbol) + increment 1 = 0 (a cell of blankEast)
  BlankStage1011.lean:81 [lapSymbols_blankStage9] decide #2: (2 : Symbol) + increment 0 = 2 (a core cell off blankEast)
  BlankStage1011.lean:85 [lapSymbols_blankStage9] decide #3: (2 : Symbol) + increment 0 = 2 (a ring cell off blankEast)
  BlankStage1011.lean:87 [lapSymbols_blankStage9] decide #4: (0 : Symbol) + increment 0 = 0 (any other cell)
  BlankStage1011.lean:94 [itinerary_blankStage10_trace] decide #1: the whole statement: indices 0-44 of the frozen itinerary of blankStage10 equal blankLap10Trace ++ [axisEdge]
  BlankStage1011.lean:99 [exists_lap_blankStage10] decide #1: 0 < 44
  BlankStage1011.lean:99 [exists_lap_blankStage10] decide #2: itinerary blankStage10 44 = axisEdge (closure)
  BlankStage1011.lean:99 [exists_lap_blankStage10] decide #3: ∀ m, m < 44 → 0 < m → itinerary blankStage10 m ≠ axisEdge (first return)
  BlankStage1011.lean:106 [visitCount_blankStage10] decide #1: 0 < 44
  BlankStage1011.lean:106 [visitCount_blankStage10] decide #2: itinerary blankStage10 44 = axisEdge (closure)
  BlankStage1011.lean:106 [visitCount_blankStage10] decide #3: ∀ m, m < 44 → 0 < m → itinerary blankStage10 m ≠ axisEdge (first return)
  BlankStage1011.lean:106 [visitCount_blankStage10] decide #4: (List.range 44).map (fun k => (itinerary blankStage10 k).cell) = blankLap10Trace.map HalfEdge.cell (the cell list of one period)
  BlankStage1011.lean:116 [lapSymbols_blankStage10] decide #1: ∀ y, y ∈ blankLap10Trace.map HalfEdge.cell → blankStage10 y + increment ((blankLap10Trace.map HalfEdge.cell).count y) = blankStage11 y (closed over the list)
  BlankStage1011.lean:119 [lapSymbols_blankStage10] decide #2: ∀ y, y ∈ blankEast → y ∈ blankLap10Trace.map HalfEdge.cell (closed inclusion)
  BlankStage1011.lean:121 [lapSymbols_blankStage10] decide #3: ∀ y, y ∈ blankCore → y ∈ blankLap10Trace.map HalfEdge.cell (closed inclusion)
  BlankStage1011.lean:123 [lapSymbols_blankStage10] decide #4: ∀ y, y ∈ blankRing → y ∈ blankLap10Trace.map HalfEdge.cell (closed inclusion)
  BlankStage1011.lean:125 [lapSymbols_blankStage10] decide #5: ∀ y, y ∈ blankThree11 → y ∈ blankLap10Trace.map HalfEdge.cell (closed inclusion)
  BlankStage1011.lean:127 [lapSymbols_blankStage10] decide #6: ∀ y, y ∈ blankTwo11 → y ∈ blankLap10Trace.map HalfEdge.cell (closed inclusion)
  BlankStage1011.lean:129 [lapSymbols_blankStage10] decide #7: ∀ y, y ∈ blankOne11 → y ∈ blankLap10Trace.map HalfEdge.cell (closed inclusion)
  BlankStage1011.lean:135 [lapSymbols_blankStage10] decide #8: (0 : Symbol) + increment 0 = 0 (a cell off the cell list of the period)
  BlankStage1011.lean:142 [itinerary_blankStage11_trace] decide #1: the whole statement: indices 0-20 of the frozen itinerary of blankStage11 equal blankStage11Trace ++ [axisEdge]
  BlankStage1011.lean:148 [exists_lap_blankStage11] decide #1: 0 < 20
  BlankStage1011.lean:148 [exists_lap_blankStage11] decide #2: itinerary blankStage11 20 = axisEdge (closure)
  BlankStage1011.lean:148 [exists_lap_blankStage11] decide #3: ∀ m, m < 20 → 0 < m → itinerary blankStage11 m ≠ axisEdge (first return)
  BlankStage1011.lean:156 [visitCount_blankStage11] decide #1: 0 < 20
  BlankStage1011.lean:156 [visitCount_blankStage11] decide #2: itinerary blankStage11 20 = axisEdge (closure)
  BlankStage1011.lean:156 [visitCount_blankStage11] decide #3: ∀ m, m < 20 → 0 < m → itinerary blankStage11 m ≠ axisEdge (first return)
  BlankStage1011.lean:156 [visitCount_blankStage11] decide #4: (List.range 20).map (fun k => (itinerary blankStage11 k).cell) = blankStage11Trace.map HalfEdge.cell (the cell list of one period)
  BlankStage1011.lean:165 [visitedIter_ten_blank] decide #1: not a tactic: the Bool `decide (0 < visitCount (lapIter 9 blank) x)` of the definition of lapVisited, written out in the `show`
  BlankStage1011.lean:171 [visitedIter_ten_blank] decide #2: ∀ y, y ∈ blankEast → y ∈ blankCore ∨ y ∈ blankRing (closed over the list)
  BlankStage1011.lean:183 [visitedIter_eleven_blank] decide #1: not a tactic: the Bool `decide (0 < visitCount (lapIter 10 blank) x)` of the definition of lapVisited, written out in the `show`
  Stage11ResidualTarget.lean:48 [stage11_odd_iff] show ×1: definitional unfolding of the goal to the stated form (no `decide`) | show parity (if x ∈ blankThree11 then 3 else if x ∈ blankTwo11 then 2 else if x ∈ blankOne11 then 1 else 0) = 
  Stage11ResidualTarget.lean:161 [blankResidualOccurrence_lower_bound_thirteen] subst ×1: substitution r := 11 from the hypothesis hr : r = 11 | subst hr
  Stage11ResidualTarget.lean:52 [stage11_odd_iff] decide #1: parity 3 = 1 (a cell of blankThree11)
  Stage11ResidualTarget.lean:56 [stage11_odd_iff] decide #2: ∀ y, y ∈ blankTwo11 → y ∉ blankOne11 (closed over the list)
  Stage11ResidualTarget.lean:57 [stage11_odd_iff] decide #3: ¬ parity 2 = 1 (a cell of blankTwo11)
  Stage11ResidualTarget.lean:61 [stage11_odd_iff] decide #4: parity 1 = 1 (a cell of blankOne11)
  Stage11ResidualTarget.lean:63 [stage11_odd_iff] decide #5: ¬ parity 0 = 1 (any other cell)
  Stage11ResidualTarget.lean:80 [stage11_odd_off_iff] decide #1: ∀ y, y ∈ blankThree11 → y ∈ blankStage11Trace.map HalfEdge.cell ∨ y ∈ blankOff11 (closed)
  Stage11ResidualTarget.lean:84 [stage11_odd_off_iff] decide #2: ∀ y, y ∈ blankOne11 → y ∈ blankStage11Trace.map HalfEdge.cell ∨ y ∈ blankOff11 (closed)
  Stage11ResidualTarget.lean:89 [stage11_odd_off_iff] decide #3: ∀ y, y ∈ blankOff11 → (y ∈ blankThree11 ∨ y ∈ blankOne11) ∧ ¬ y ∈ blankStage11Trace.map HalfEdge.cell (closed)
  Stage11ResidualTarget.lean:120 [stage11Nearby_even] decide #1: ∀ y, y ∈ blankOff11 → ∃ q, q ∈ stage11Nearby ⟨y, Side.north⟩ ∧ parity (blankStage11 q.cell) = 0 (closed over the list; the frozen stage-11 tiling at explicit half-edges)
  Stage11ResidualTarget.lean:122 [stage11Nearby_even] decide #2: ∀ y, y ∈ blankOff11 → ∃ q, q ∈ stage11Nearby ⟨y, Side.east⟩ ∧ parity (blankStage11 q.cell) = 0 (closed over the list; the frozen stage-11 tiling at explicit half-edges)
  Stage11ResidualTarget.lean:124 [stage11Nearby_even] decide #3: ∀ y, y ∈ blankOff11 → ∃ q, q ∈ stage11Nearby ⟨y, Side.south⟩ ∧ parity (blankStage11 q.cell) = 0 (closed over the list; the frozen stage-11 tiling at explicit half-edges)
  Stage11ResidualTarget.lean:126 [stage11Nearby_even] decide #4: ∀ y, y ∈ blankOff11 → ∃ q, q ∈ stage11Nearby ⟨y, Side.west⟩ ∧ parity (blankStage11 q.cell) = 0 (closed over the list; the frozen stage-11 tiling at explicit half-edges)
  Stage11ResidualTarget.lean:145 [stage11_no_allOddCornerFreeResidual] decide #1: ¬ (0 : Parity) = 1 (the closing absurdity, after 0 = 1 is obtained from the even cell and clause (d))
  Stage11ResidualTarget.lean:160 [blankResidualOccurrence_lower_bound_thirteen] decide #1: ∀ m : Nat, m < 13 → 11 ≤ m → m % 2 = 1 → m = 11 (bounded, closed)
  totals per module and token (each decide occurrence counted once; show/subst/set_option lines counted once each): BlankStage1011 decide 31, BlankStage1011 set_option 4, BlankStage1011 show 6, Stage11ResidualTarget decide 14, Stage11ResidualTarget show 1, Stage11ResidualTarget subst 1

PART 2: every code line where a hypothesis of type AllOddCornerFreeResidual, BlankResidualOccurrence or StageAnchorFree occurs (statement, introduction, destructuring, projection, application), with the components used.
  Stage11ResidualTarget.lean:140 [stage11_no_allOddCornerFreeResidual] statement: ¬ AllOddCornerFreeResidual (lapIter 11 blank) (visitedIter 11 blank emptyVisited) p for every p (the type contains lapSymbols (lapIter 11 blank), unreduced, inside StageAnchorFree)
      | theorem stage11_no_allOddCornerFreeResidual : ∀ p : LatticeHalfEdge, ¬ AllOddCornerFreeResidual (lapIter 11 blank) (visitedIter 11 blank emptyVisited)
  Stage11ResidualTarget.lean:141 [stage11_no_allOddCornerFreeResidual] h : AllOddCornerFreeResidual (lapIter 11 blank) (visitedIter 11 blank emptyVisited) p introduced
      | intro p h
  Stage11ResidualTarget.lean:142 [stage11_no_allOddCornerFreeResidual] h passed WHOLE to the reviewed allOddCornerFreeResidual_own_cell (no component of h projected here; the reviewed theorem (Stage5ResidualTarget.lean:68) destructures it as ⟨hK, _, _, hodd, _⟩ and uses only clause (d) and the second conjunct (.2.1) of StageAnchorFree, both at p's own cell); its result (parity (lapIter 11 blank p.cell) = 1, ¬ GammaCell (lapIter 11 blank) p.cell) is destructured; no lookahead term in the result type
      | obtain ⟨hodd, hoff⟩ := allOddCornerFreeResidual_own_cell _ _ p h
  Stage11ResidualTarget.lean:144 [stage11_no_allOddCornerFreeResidual] h DESTRUCTURED: the first component (StageAnchorFree ..., which holds the two lookahead conjuncts) bound as _, (b) _, (c) _, (d) as hall, (e) _; only hall is used
      | obtain ⟨_, _, _, hall, _⟩ := h
  Stage11ResidualTarget.lean:145 [stage11_no_allOddCornerFreeResidual] hall (clause (d)) APPLIED at the even cell w of the component (hconn from stage11_component_has_even_cell): parity (lapIter 11 blank w) = 1, against heven
      | exact absurd (heven.symm.trans (hall w s hconn)) (by decide)
  Stage11ResidualTarget.lean:148 [no_blankResidualOccurrence_eleven] statement: ¬ BlankResidualOccurrence 11 p for every p
      | theorem no_blankResidualOccurrence_eleven : ∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 11 p := by
  Stage11ResidualTarget.lean:149 [no_blankResidualOccurrence_eleven] h : BlankResidualOccurrence 11 p introduced
      | intro p h
  Stage11ResidualTarget.lean:150 [no_blankResidualOccurrence_eleven] h DESTRUCTURED: the first component (11 % 2 = 1) bound as _; the second, hres : AllOddCornerFreeResidual (lapIter 11 blank) (visitedIter 11 blank emptyVisited) p, kept whole
      | obtain ⟨_, hres⟩ := h
  Stage11ResidualTarget.lean:151 [no_blankResidualOccurrence_eleven] hres passed WHOLE to stage11_no_allOddCornerFreeResidual
      | exact stage11_no_allOddCornerFreeResidual p hres
  Stage11ResidualTarget.lean:156 [blankResidualOccurrence_lower_bound_thirteen] statement: BlankResidualOccurrence r p → 13 ≤ r (r a variable; lapIter r blank unreduced)
      | theorem blankResidualOccurrence_lower_bound_thirteen : ∀ (r : Nat) (p : LatticeHalfEdge), BlankResidualOccurrence r p → 13 ≤ r := by
  Stage11ResidualTarget.lean:157 [blankResidualOccurrence_lower_bound_thirteen] h : BlankResidualOccurrence r p introduced
      | intro r p h
  Stage11ResidualTarget.lean:158 [blankResidualOccurrence_lower_bound_thirteen] h passed WHOLE to the reviewed blankResidualOccurrence_lower_bound_eleven (11 ≤ r)
      | have h11 : 11 ≤ r := blankResidualOccurrence_lower_bound_eleven r p h
  Stage11ResidualTarget.lean:160 [blankResidualOccurrence_lower_bound_thirteen] h PROJECTED: h.1 : r % 2 = 1, the first component of BlankResidualOccurrence r p (the parity of r); the second component is not projected
      | · have hr : r = 11 := (by decide : ∀ m : Nat, m < 13 → 11 ≤ m → m % 2 = 1 → m = 11) r hlt h11 h.1
  Stage11ResidualTarget.lean:162 [blankResidualOccurrence_lower_bound_thirteen] h (now BlankResidualOccurrence 11 p, after subst r := 11) passed WHOLE to absurd against no_blankResidualOccurrence_eleven
      | exact absurd h (no_blankResidualOccurrence_eleven p)

Numeric projections in the code of the new modules (.1, .2, .2.1, ...): Stage11ResidualTarget.lean:160 h.1

The predicate names AllOddCornerFreeResidual / BlankResidualOccurrence / StageAnchorFree in the CODE of BlankStage1011.lean (expected none): []

PROBLEMS: none
EVALUATION SITES PASS
```

Notes on these sites. Every `decide` of Part 1 is a closed statement about explicit lists, explicit fields of stages
9, 10 and 11, the frozen itineraries of `blankStage10` (indices 0..44) and `blankStage11` (indices 0..20), `Fin 4` sums,
parities and bounded natural numbers; two `decide` occurrences are the Bool of `lapVisited` written out in a `show`,
not tactics. The four `set_option maxRecDepth 4096 in` lines stand before [S4], [S5], [S9], [S10]: round C1
(2026-11-18 23:42:15..23:42:19) compiled the combined draft with no option anywhere and failed at exactly the closure
`decide` of these four theorems ("maximum recursion depth has been reached"), and each per-theorem necessity probe
(probes/<name>.lean, 2026-11-19 00:14:37..00:14:39) fails the same way without the option; no other theorem needed it.
In Part 2, the unreduced lookahead terms occur only inside the types listed there (the type of [S19] and the
hypotheses h and hres of [S19]-[S21]): the `StageAnchorFree` component is bound as `_` in [S19], the first component of
`BlankResidualOccurrence 11 p` (the parity of 11) as `_` in [S20], and in [S21] only `h.1`, the parity of r, is
projected; the reviewed own-cell lemma takes clause (d) and the second conjunct of `StageAnchorFree` at p's own cell.

## 6. Scratch evaluations (`#eval`)

- Of the 64 scratch Lean files scanned in section 7 (scratch_scan_r2.txt), two contain `#eval` and none contains
  `#reduce`.
- (1) A/own_eval.lean (Phase 0, round R1 2026-11-18 23:14:28..23:14:35, exit 0; 20 `#eval` E1-E20 and 11 closed
  `decide` examples K1-K11; evidence copies own_eval.lean.txt, own_eval_output.txt), described in the next items.
- (2) A/nearby_eval.lean (Phase A, round E-N 2026-11-19 00:18:15, exit 0; 3 `#eval` N1-N3; evidence copies
  nearby_eval.lean.txt, nearby_eval_output.txt): it imports the placed Stage11ResidualTarget and evaluates only the
  fixed `stage11Nearby` (`cross` and the internal matching of `tiling blankStage11`), `parity` and `blankStage11` at the
  cells of the entries, and the explicit list `blankOff11`, with my two scratch definitions nbCands (the 64 half-edges)
  and nbFirstEven; bounds: 64 half-edges, 3 entries each; result (64, [34, 22, 8], true), the eight position-2
  half-edges, and every even entry cell of symbol 0. Stage range: the frozen stage-11 tiling only.
- Mechanical listing of the names in the code of nearby_eval.lean (outside comments, import and open lines;
  made by this script):
  - heads (not my own definitions, binders or keywords): LatticeHalfEdge, List, List.range, Nat, Option, Prod.snd, Side.east, Side.north, Side.south, Side.west, blankOff11.flatMap, blankStage11, parity, stage11Nearby
  - names after a dot: all, cell, east, filter, find?, flatMap, getD, isSome, length, map, north, range, side, snd, south, west, zip
  - numeric projections .1/.2 at the code lines (numbered with the import and open lines removed): 19 (file line 21)
  - my own definitions (2): nbCands, nbFirstEven
- The items below describe own_eval.lean.
- Bounds: first-return searches over the indices 1..1000; listings of one period and its closing index (5, 45 and 21
  indices); Q-orbits of at most 21 iterates; field, count and set comparisons on the box [-8, 7]^2 (256 cells); the 64
  candidate half-edges with 4 iterates each.
- What it evaluates: `itinerary` and the map Q of the curve graph of `tiling` and its iterates at the explicit fields
  `blankStage9` (reviewed), own10 and own11 (my stage-10 and stage-11 fields); the counting-rule stand-in ownLapByCount
  applied to `blankStage9` and own10 only; my visited-set formulas ownV9, ownV10, ownV11; explicit lists. Stage range:
  stages <= 11; the stage-11 objects as frozen geometry only.
- Mechanical listing of the names in the code of own_eval.lean (outside comments, import and open lines; made by this
  script):
  - heads (not my own definitions, binders or keywords): Bool, Cell, HalfEdge.cell, Int, LatticeHalfEdge, List, List.range, Nat, Option, Rotor.right, Side, Side.east, Side.north, Side.south, Side.west, Symbol, SymbolField, axisEdge, blankCore, blankEast, blankEast.all, blankEastTrace, blankRing, blankStage9, cross, increment, itinerary, min, parity, rotorOf, tiling
  - names after a dot: Q, all, cell, contains, count, curveGraph, east, eraseDups, filter, find?, flatMap, foldl, isSome, length, map, north, power, range, right, side, south, toNat, west
  - numeric projections .1/.2 on cell pairs at the code lines (numbered with the import and open lines removed): 132, 135 (file lines 134, 137)
  - my own definitions (28): own10, own11, ownAnchorStep, ownAround, ownBox, ownCandidateHalfEdges, ownCandidates, ownCells, ownCount, ownEvenStep, ownFirstReturn, ownFirstReturnAux, ownLapByCount, ownLoopCellsU, ownLoopSWs, ownOne, ownOrbit, ownOuter18, ownPeriodFacts, ownSW, ownSides, ownThree, ownTrace10, ownTrace11, ownTwo, ownV10, ownV11, ownV9

## 7. The scan of my scratch Lean files (inserted verbatim from scratch_scan_r2.txt, the rerun of 2026-11-19 00:18:35;
the first run, scratch_scan.txt of 00:15:04, preceded the file nearby_eval.lean)

```
scratch Lean files scanned (walk of A, not entering the copies of repository trees dry/, replica/, vsh_replica/, inclroot/, inclfail/, the shim directory, or the scope-control copy directories *_nc*): 64
  All.lean                                         six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  aux_probe.lean                                   six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  check_names.lean                                 six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  combined_r01.lean                                six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  combined_r02.lean                                six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  combined_r02_tail.lean                           six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/companions.lean                             six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K1.lean                                 six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K10.lean                                six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K11.lean                                six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K12.lean                                six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K13.lean                                six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K14.lean                                six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K15.lean                                six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K16.lean                                six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K17.lean                                six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K18.lean                                six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K19.lean                                six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K2.lean                                 six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K20.lean                                six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K3.lean                                 six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K4.lean                                 six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K5.lean                                 six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K6.lean                                 six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K7.lean                                 six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K8.lean                                 six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/neg/K9.lean                                 six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  conf/statement_conformance.lean                  six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/companions.lean                         six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/companions_r2.lean                      six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K1.lean                             six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K10.lean                            six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K11.lean                            six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K12.lean                            six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K13.lean                            six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K14.lean                            six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K15.lean                            six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K16.lean                            six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K17.lean                            six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K18.lean                            six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K19.lean                            six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K2.lean                             six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K20.lean                            six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K3.lean                             six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K4.lean                             six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K5.lean                             six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K6.lean                             six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K7.lean                             six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K8.lean                             six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/neg/K9.lean                             six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  dry_conf/statement_conformance.lean              six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  kernel_footprint_probe.lean                      six words: ['axiom']; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  nearby_eval.lean                                 six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 3 #reduce 0
  out1/BlankStage1011.lean                         six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  out1/Stage11ResidualTarget.lean                  six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  out2/BlankStage1011.lean                         six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  out2/Stage11ResidualTarget.lean                  six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  own_eval.lean                                    six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 20 #reduce 0
  probes/exists_lap_blankStage10.lean              six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  probes/exists_lap_blankStage11.lean              six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  probes/visitCount_blankStage10.lean              six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  probes/visitCount_blankStage11.lean              six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  tailprobe/BlankStage1011_tail.lean               six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
  tailprobe/Stage11ResidualTarget_tail.lean        six words: []; index >= 12 (code): []; lap/visited update of the stage-11 field: []; #eval 0 #reduce 0
files with #eval or #reduce: {'nearby_eval.lean': (3, 0), 'own_eval.lean': (20, 0)}
```

The word found in kernel_footprint_probe.lean is that of its print command, the probe prescribed by step 15 of the
brief (one command per new name); no scratch Lean file outside the directories named in its first line names a stage
index >= 12 in code or updates the stage-11 field or a visited set by the stage-11 traversal.

## 8. Classes of file NOT vouched for by this name scan

- The generated `#check` listing of every declaration: A/dry/scripts/parity/TheoremStatements.lean (the dry run) and
  the regenerated scripts/parity/TheoremStatements.lean (the verifier); they name every declaration of every Parity
  module.
- The copies of repository trees in A: A/dry (the 227 Parity modules, the closed modules among them, as copied files),
  A/replica (the refusal rehearsal) and A/vsh_replica (the root verify.sh run), and the copies of the two new modules
  and evidence files in A/inclroot and A/inclfail (the inclusion dry run and failure test). They were made by copy
  commands of mine (A/dry: a python3 -I copy of the `git ls-files` Parity names and of the generator; A/replica and
  A/vsh_replica: rsync) and read by the prescribed tools as those read the repository (the generator and Lean in round
  D1, the guard of the rehearsal, verify.sh, inclusion_check.py); commands of mine also read single files inside them
  (for example the dry listing, by the diff of 2026-11-19 00:04:59, and the three files that verify.sh regenerated, by
  the comparison of 00:13:41). The name scan of section 7 does not enter them (its first line). A/replica and
  A/vsh_replica were removed in step 17 (2026-11-19 00:29); A/dry, A/inclroot and A/inclfail are kept.
- The scope-control TEXT copies (the directories dry_nc1, dry_nc2, dry_nc4, dry_nc5, final_nc1, final_nc2, final_nc4,
  final_nc5 of *.lean.txt module copies, the NC3 statement copies dry_nc3_statements.txt and final_nc3_statements.txt,
  and dry_/final_nc6_K2.lean.txt, dry_/final_nc7_K19.lean.txt): NC1 and NC6 carry a stage index >= 12 after
  `lapIter`, NC2 `lapSymbols` applied to the stage-11 field, NC7 the index shift to `BlankResidualOccurrence 9` -- as
  text only; their names do not end in `.lean`, and no compile round of rounds.txt names them.

## 9. The negative controls

Lean-level controls (step 13): the TEXT of each control file was scanned by scope_scan.py rule (f) -- (f1) no stage
index >= 12, (f2) no lap or visited-set update of the stage-11 field, (f3) none of the words of (b1), (f4) the
sequence of stage numerals equal to that of the fixed statement each control was made from -- before it was
compiled (dry: 2026-11-18 23:58:51; final: 2026-11-19 00:11:16). The final classification, verbatim:

```
Classification of the twenty Lean-level rejected-proof controls K1-K20 (run_controls.py, python3 -I), each run ALONE
with `lake env lean` (the repository as the directory in effect) and the two diagnostics options before it.
Columns: control; result class; errors; exit; seconds; the watched declarations (StageAnchorFree, GammaCell,
CompanionCell, lapSymbols, lapIter, visitedIter, lapVisited, visitCount) listed in the diagnostics, with their
categories ("none" if none is listed); the status of the mutated statement (from the companion file).

K1   TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K1] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 1; reduction unfolded reducible declarations: 6; type_class used instances: 21
      unfolded declarations (reduction / kernel), all listed: AllOddCornerFreeResidual ↦ 2
      error: K1.lean:7:118: error: Type mismatch
K2   TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K2] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 9; reduction unfolded reducible declarations: 11; type_class used instances: 20; def_eq heuristic for solving `f a =?= f b`: 3
      unfolded declarations (reduction / kernel), all listed: BEq.beq ↦ 56, Prod.rec ↦ 56, List.elem ↦ 28, List.rec ↦ 28, decidable_of_decidable_of_iff ↦ 20, OfNat.ofNat ↦ 12, blankEast ↦ 2, blankStage10 ↦ 2, blankStage9 ↦ 2
      error: K2.lean:7:44: error: Type mismatch
K3   TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K3] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 13; reduction unfolded reducible declarations: 12; type_class used instances: 20; def_eq heuristic for solving `f a =?= f b`: 2
      unfolded declarations (reduction / kernel), all listed: BEq.beq ↦ 56, Prod.rec ↦ 56, List.elem ↦ 28, List.rec ↦ 28, decidable_of_decidable_of_iff ↦ 20, OfNat.ofNat ↦ 5, Neg.neg ↦ 4, blankEast ↦ 4, blankThree11 ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, blankStage10 ↦ 2, blankStage11 ↦ 2
      error: K3.lean:7:45: error: Type mismatch
K4   TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K4] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded reducible declarations: 6; type_class used instances: 22; kernel unfolded declarations: 1
      unfolded declarations (reduction / kernel), all listed: outParam ↦ 1
      error: K4.lean:7:100: error: Type mismatch
K5   TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K5] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded reducible declarations: 7; type_class used instances: 25; kernel unfolded declarations: 9
      unfolded declarations (reduction / kernel), all listed: instOfNatNat ↦ 2, OfNat.ofNat ↦ 2, instAddNat ↦ 1, instHAdd ↦ 1, outParam ↦ 1, Add.add ↦ 1, HAdd.hAdd ↦ 1, Parity ↦ 1, SymbolField ↦ 1
      error: K5.lean:7:76: error: Type mismatch
K6   TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K6] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 7; reduction unfolded reducible declarations: 11; type_class used instances: 22; def_eq heuristic for solving `f a =?= f b`: 1; kernel unfolded declarations: 2
      unfolded declarations (reduction / kernel), all listed: List.rec ↦ 8, OfNat.ofNat ↦ 5, Neg.neg ↦ 4, blankLap10Trace ↦ 3, blankStage11Trace ↦ 3, Int.rec ↦ 2, Nat.rec ↦ 2, outParam ↦ 1, LatticeHalfEdge ↦ 1
      error: K6.lean:7:96: error: Type mismatch
K7   TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K7] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 12; reduction unfolded reducible declarations: 15; type_class used instances: 28; def_eq heuristic for solving `f a =?= f b`: 8; kernel unfolded declarations: 2
      unfolded declarations (reduction / kernel), all listed: BEq.beq ↦ 144, Prod.rec ↦ 128, Int.rec ↦ 108, List.rec ↦ 24, List.countP.go ↦ 12, OfNat.ofNat ↦ 8, Neg.neg ↦ 6, List.count ↦ 4, List.countP ↦ 4, Nat.rec ↦ 4, blankLap10Trace ↦ 3, blankStage11Trace ↦ 3, Cell ↦ 1, LatticeHalfEdge ↦ 1
      error: K7.lean:7:97: error: Type mismatch
K8   TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K8] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded reducible declarations: 5; type_class used instances: 21
      unfolded declarations (reduction / kernel), all listed: none
      error: K8.lean:7:55: error: Type mismatch
K9   TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: not known (no companion; it holds vacuously if no occurrence exists at all)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 2; reduction unfolded reducible declarations: 3; type_class used instances: 23
      unfolded declarations (reduction / kernel), all listed: LE.le ↦ 15, OfNat.ofNat ↦ 7
      error: K9.lean:7:85: error: Type mismatch
K10  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K10] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 13; reduction unfolded reducible declarations: 12; type_class used instances: 19; def_eq heuristic for solving `f a =?= f b`: 2
      unfolded declarations (reduction / kernel), all listed: BEq.beq ↦ 56, Prod.rec ↦ 56, List.elem ↦ 28, List.rec ↦ 28, decidable_of_decidable_of_iff ↦ 20, OfNat.ofNat ↦ 5, Neg.neg ↦ 4, blankEast ↦ 4, blankThree11 ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, blankStage10 ↦ 2, blankStage11 ↦ 2
      error: K10.lean:7:51: error: Type mismatch
K11  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K11] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 9; reduction unfolded reducible declarations: 10; type_class used instances: 22; def_eq heuristic for solving `f a =?= f b`: 1; kernel unfolded declarations: 1
      unfolded declarations (reduction / kernel), all listed: Append.append ↦ 14, HAppend.hAppend ↦ 14, List.rec ↦ 8, OfNat.ofNat ↦ 5, Neg.neg ↦ 4, blankLap10Trace ↦ 3, blankStage11Trace ↦ 3, Int.rec ↦ 2, Nat.rec ↦ 2, outParam ↦ 1
      error: K11.lean:7:90: error: Type mismatch
K12  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K12] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 13; reduction unfolded reducible declarations: 12; type_class used instances: 19; def_eq heuristic for solving `f a =?= f b`: 2
      unfolded declarations (reduction / kernel), all listed: BEq.beq ↦ 56, Prod.rec ↦ 56, List.elem ↦ 28, List.rec ↦ 28, decidable_of_decidable_of_iff ↦ 20, OfNat.ofNat ↦ 5, Neg.neg ↦ 4, blankEast ↦ 4, blankThree11 ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, blankStage10 ↦ 2, blankStage11 ↦ 2
      error: K12.lean:7:52: error: Type mismatch
K13  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K13] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 6; reduction unfolded reducible declarations: 9; type_class used instances: 25; kernel unfolded declarations: 9
      unfolded declarations (reduction / kernel), all listed: OfNat.ofNat ↦ 5, Neg.neg ↦ 4, Int.rec ↦ 2, Nat.rec ↦ 2, blankOff11 ↦ 2, blankOne11 ↦ 2, instOfNatNat ↦ 2, OfNat.ofNat ↦ 2, instAddNat ↦ 1, instHAdd ↦ 1, outParam ↦ 1, Add.add ↦ 1, HAdd.hAdd ↦ 1, Parity ↦ 1, SymbolField ↦ 1
      error: K13.lean:7:111: error: Type mismatch
K14  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K14] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 9; reduction unfolded reducible declarations: 10; type_class used instances: 22; def_eq heuristic for solving `f a =?= f b`: 1; kernel unfolded declarations: 1
      unfolded declarations (reduction / kernel), all listed: Append.append ↦ 14, HAppend.hAppend ↦ 14, List.rec ↦ 8, OfNat.ofNat ↦ 5, Neg.neg ↦ 4, blankLap10Trace ↦ 3, blankStage11Trace ↦ 3, Int.rec ↦ 2, Nat.rec ↦ 2, outParam ↦ 1
      error: K14.lean:7:92: error: Type mismatch
K15  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K15] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 12; reduction unfolded reducible declarations: 15; type_class used instances: 28; def_eq heuristic for solving `f a =?= f b`: 8; kernel unfolded declarations: 2
      unfolded declarations (reduction / kernel), all listed: BEq.beq ↦ 144, Prod.rec ↦ 128, Int.rec ↦ 108, List.rec ↦ 24, List.countP.go ↦ 12, OfNat.ofNat ↦ 8, Neg.neg ↦ 6, List.count ↦ 4, List.countP ↦ 4, Nat.rec ↦ 4, blankLap10Trace ↦ 3, blankStage11Trace ↦ 3, Cell ↦ 1, LatticeHalfEdge ↦ 1
      error: K15.lean:7:99: error: Type mismatch
K16  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: TRUE (proved by companion [K16]: p's own half-edge; the offered theorem is still not a proof of it)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 2; reduction unfolded reducible declarations: 7; type_class used instances: 24; def_eq heuristic for solving `f a =?= f b`: 1; kernel unfolded declarations: 9
      unfolded declarations (reduction / kernel), all listed: OfNat.ofNat ↦ 14, Configuration ↦ 1, instOfNatNat ↦ 2, OfNat.ofNat ↦ 2, instAddNat ↦ 1, instHAdd ↦ 1, Add.add ↦ 1, HAdd.hAdd ↦ 1, LatticeHalfEdge ↦ 1, Parity ↦ 1, SymbolField ↦ 1
      error: K16.lean:7:226: error: Type mismatch
K17  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K17] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded reducible declarations: 8; type_class used instances: 25; kernel unfolded declarations: 10
      unfolded declarations (reduction / kernel), all listed: instOfNatNat ↦ 2, OfNat.ofNat ↦ 2, instAddNat ↦ 1, instHAdd ↦ 1, outParam ↦ 1, Add.add ↦ 1, HAdd.hAdd ↦ 1, LatticeHalfEdge ↦ 1, Parity ↦ 1, SymbolField ↦ 1
      error: K17.lean:7:125: error: Type mismatch
K18  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K18] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded reducible declarations: 6; type_class used instances: 22; kernel unfolded declarations: 1
      unfolded declarations (reduction / kernel), all listed: outParam ↦ 1
      error: K18.lean:7:84: error: Type mismatch
K19  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K19] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded declarations: 1; reduction unfolded reducible declarations: 3; type_class used instances: 21
      unfolded declarations (reduction / kernel), all listed: BlankResidualOccurrence ↦ 2
      error: K19.lean:7:65: error: Type mismatch
K20  TYPE MISMATCH errors 1 exit 1   0.4 s | watched: none | mutated statement: refuted (companion [K20] in the companion file, kernel-checked)
      diagnostic categories (number of declarations listed): reduction unfolded reducible declarations: 5; type_class used instances: 21
      unfolded declarations (reduction / kernel), all listed: none
      error: K20.lean:7:55: error: Type mismatch

by class: {'TYPE MISMATCH': 20}
every control rejected with exactly one error: True
```

A rejected proof shows only that the offered theorem is not a proof of the mutated statement. The companion file
(one file, final round Q2, 2026-11-19 00:11:17, exit 0, no output) refutes the mutated statements of K1-K8, K10-K15
and K17-K20 and proves that of K16; K9 has no companion (whether its mutated statement holds is not known; it holds
vacuously if no occurrence exists at all). No control timed out. The diagnostics list `AllOddCornerFreeResidual` (K1)
and `BlankResidualOccurrence` (K19) as unfolded, explicit fields, traces and lists for others, and none of
`StageAnchorFree`, `GammaCell`, `CompanionCell`, `lapSymbols`, `lapIter`, `visitedIter`, `lapVisited`, `visitCount`.

Scope-scan controls (step 6), on TEXT copies only (final run; the dry run gave the same exit statuses):

```
scope_scan.py on the NC1 copy: exit 1 (observed); its PROBLEM lines:
PROBLEM (b1) BlankStage1011: ['lapIter 12'] []
PROBLEM (c) source statements differ from the fixed blocks: ['lapIter_eleven_blank']
scope_scan.py on the NC2 copy: exit 1 (observed); its PROBLEM lines:
PROBLEM (b2) BlankStage1011: lapSymbols in a form or module not allowed: ['nkStage10) (lapSymbols blankStage11) theor']
scope_scan.py with the placed modules, the NC3 copy and the conformance output: exit 1 (observed); its PROBLEM lines:
PROBLEM (c) printed: [S19] is the universally quantified negation of the target at stage 11
PROBLEM (d) printed statement of stage11_no_allOddCornerFreeResidual differs from the conformance type
scope_scan.py on the NC4 copy: exit 1 (observed); its PROBLEM lines:
PROBLEM (b4) a `.2.2` projection occurs in Stage11ResidualTarget.lean.txt (lookahead guard)
scope_scan.py on the NC5 copy: exit 1 (observed); its PROBLEM lines:
PROBLEM (e) the proof of [S21] blankResidualOccurrence_lower_bound_thirteen lacks ['no_blankResidualOccurrence_eleven']
scope_scan.py with the placed modules and --negative on the NC6 copy: exit 1 (observed); its PROBLEM lines:
PROBLEM (f) the control file final_nc6_K2.lean.txt: ['lapIter 12'] [] [] ["K2 (from [S2]): ['12'] vs ['10']"] []
scope_scan.py with the placed modules and --negative on the NC7 copy: exit 1 (observed); its PROBLEM lines:
PROBLEM (f) the control file final_nc7_K19.lean.txt: [] [] [] ["K19 (from [S20]): ['9'] vs ['11']"] []
exit statuses NC1, NC2, NC3, NC4, NC5, NC6, NC7: [1, 1, 1, 1, 1, 1, 1] (each must be 1): all as required
```

## 10. Closing sentences

No new module, probe or scratch file of the agent evaluates anything about stage 12. The prescribed verifier run,
the root `verify.sh` replica and the dry run of the statement listing and kernel audit re-check or list every
existing module; what the existing modules evaluate was not inspected for this statement.
