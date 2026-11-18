# Stage-3 detached components against the all-odd, corner-free residual target (m6-stage3-residual-components)

**Status.** Verdict **B. No occurrence at stage 3.** As the commission requires for B, every representative
fails a required clause, and coverage gives a theorem excluding the target for every half-edge p at
stage 3. The excluding condition is clause (d), all-oddness: for EVERY half-edge p the stage-3
component of p contains a cell whose stage-3 symbol is even ([S32], [S33]), so the target fails for
every p ([S35]; the five clauses written out, [S36]; the return form at r = 3, [S37]). Independently,
each of the twelve candidates fails a STAGE-3 conjunct of `StageAnchorFree` ([S34]): the four inner
loops through the current origin curve (second conjunct), the eight outer loops through an unvisited
cell (first conjunct). Clauses (b), (c) and (e) were checked on every candidate and are not needed.
The two lookahead conjuncts of `StageAnchorFree` were neither evaluated nor used: not checked — not
needed for exclusion; no lookahead obligation arises. EVERY fixed statement closed EXACTLY as stated:
the definitions [D1]–[D13] and the theorems [S1]–[S38] of the orchestrating session's fixed
statements, inserted into three new modules by script and checked against their blocks by the
conformance file (38 of 38 statements, 13 of 13 definitions). No helper lemma was added, no
hypothesis was added or dropped, and no `set_option` was needed. PROVED (kernel-checked) means a
declaration of this milestone verified by its single verifier run (2026-11-18 00:22:39–00:25:25,
exit 0, `verify_parity: PASS`). All times are GMT. Beyond the commission's list, both added by the
orchestrating session when it fixed the statements and both inside stages 0–3: [S14] (the count) and
[S38] (no occurrence at the odd return 1 either). The orchestrating session re-checked the result
with its own commands before placing this report (Verification, last part). It changed no theorem
statement, number or verdict; its one correction of the agent's prose and its other changes to the
returned text are named under Incidents.

## §A The target

With σ₃ = `lapIter` (Transport.lean:57) 3 `blank` (Returns.lean:44) and V₃ = `visitedIter`
(Transport.lean:61) 3 blank `emptyVisited` (Returns.lean:51), the commission's conjunction (a)–(e)
is [D12] at (σ₃, V₃), and [D13] adds that the index is odd. Verbatim:

```lean
def AllOddCornerFreeResidual (σ : SymbolField) (V : Cell → Bool) (p : LatticeHalfEdge) : Prop :=
  StageAnchorFree σ V p ∧
  ¬ MeetsLine (tiling σ) p ∧
  (∀ q : LatticeHalfEdge, (tiling σ).CurveConnected p q → AboveLine q) ∧
  (∀ (w : Cell) (s : Side), (tiling σ).CurveConnected p ⟨w, s⟩ → parity (σ w) = 1) ∧
  (∀ (w : Cell) (s : Side), (tiling σ).CurveConnected p ⟨w, s⟩ → ¬ IsCornerCell V w)
def BlankResidualOccurrence (r : Nat) (p : LatticeHalfEdge) : Prop :=
  r % 2 = 1 ∧ AllOddCornerFreeResidual (lapIter r blank) (visitedIter r blank emptyVisited) p
```

The predicates are the repository's: `StageAnchorFree` (ComponentToggle.lean:346), `MeetsLine`
(AxisIncidence.lean:48), `AboveLine` (AxisEdges.lean:219), `parity` (Symbols.lean:31) and
`IsCornerCell` (CornerCells.lean:28). A cell of K(p) is a cell carrying a half-edge curve-connected
to p. `StageAnchorFree σ₃ V₃ p` asks four conjuncts of every such cell w:
1. `V₃ w = true`: visited at stage 3 (a stage-3 statement);
2. `¬ GammaCell σ₃ w`: off Γ₃ through either arc (a stage-3 statement; `GammaCell` (Companions.lean:38));
3. `¬ GammaCell (lapSymbols σ₃) w`: off Γ₄ (LOOKAHEAD);
4. `¬ CompanionCell (lapSymbols σ₃) w`: off the companions attached by lap 4 (LOOKAHEAD;
   `CompanionCell` (Companions.lean:41)).

[D12] at (σ_r, V_r) is Occ.1 ∧ Occ.2 ∧ Occ.3 ∧ Occ.4 ∧ Occ.5 of
docs/m6_all_odd_residual_occurrence_report.md §1 (its lines 48–55), clause for clause and in that
order, and [D13] is Occ(r, p).

## §B The stage-3 tiling, V₃ and the candidate population

The tiling. σ₃ = `blankStage3` (BlankEarlyStages.lean:50) by `lapIter_three_blank`
(BlankEarlyStages.lean:204); it takes the values 0 and 1, both of rotor `left` (`rotorOf`
(Symbols.lean:34)), so the stage-3 tiling is the all-left configuration `allLeft`
(FiniteSupport.lean:41) ([S2]). Its components are certified complete by [S1]: by
`allLeft_power_four` (FiniteSupport.lean:66) the frozen map Q has period 4 at every half-edge; by
`connected_iff_two_orbits` (OrbitCorrespondence.lean:153) a half-edge connected to p lies in the
orbit of p or of `cross p`; `orbit_iff_period_representatives` (FiniteCycles.lean:72) reduces each
orbit to its first four iterates. So the component of p is EXACTLY the eight half-edges of the two
directed periods, `allLeftOrbits` (AllLeftLoops.lean:26): the exit and the entry half-edges of a
four-arc loop around one lattice vertex. [S3] transports this to the stage-3 tiling. No path prefix
is used.

The visited set. [S4] is derived from the reviewed update `visitedIter_succ'` (Returns.lean:117) at
k = 2, `lapVisited` (Lap.lean:88), `visitedIter_two_blank` (BlankEarlyStages.lean:208) and
`visitCount_blankStage2` (BlankEarlyStages.lean:124): V₃ is the core and the ring, the 4 × 4 block
[-2, 1]². It is not the support of the stage-3 symbols, which is the ring only (the core carries 0
again). [S5]: the odd cells of σ₃ are exactly the ring. [S6]: the corner cells of V₃ under the exact
`IsCornerCell` are exactly the four block corners (1, 1), (-2, 1), (-2, -2), (1, -2) ([D8]), through
`isCornerCell_iff_pairs` (CornerCells.lean:49), all four orientations.

The candidates. A loop is named by its anchor c, the cell whose south-west corner is the loop's
centre, and represented by ⟨c, south⟩. Its half-edges are `loopHalfEdges c` [D2] (the orbit of
⟨c, south⟩, then that of its crossing partner) and its cells `loopCells c` [D3]: c, c - (1, 0),
c - (1, 1), c - (0, 1). For each of the twelve anchors [D6] these ARE the complete half-edge and
cell sets of the stage-3 component ([S7]–[S9]). [S10]: every side of every ring cell, hence both
arcs, lies on a candidate. [S11]: distinct anchors give distinct components (deduplication by proved
component equality). [S12]: every candidate passes a ring cell; [S14]: twelve. The components
contain core cells (inner loops) and cells outside the visited block (outer loops); they are not
restricted to the ring.

```
[S1] allLeft_connected_iff : ∀ (p q : LatticeHalfEdge), allLeft.CurveConnected p q ↔ q ∈ allLeftOrbits p
[S2] tiling_stage3_eq_allLeft : tiling (lapIter 3 blank) = allLeft
[S4] visitedIter_three_blank : ∀ (x : Cell), visitedIter 3 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈
    blankRing
[S6] stage3_corner_iff : ∀ (x : Cell), IsCornerCell (visitedIter 3 blank emptyVisited) x ↔ x ∈ stage3Corners
[S8] stage3_component_iff : ∀ (c : Cell), c ∈ stage3Anchors → ∀ (q : LatticeHalfEdge), (tiling (lapIter 3
    blank)).CurveConnected { cell := c, side := Side.south } q ↔ q ∈ loopHalfEdges c
[S10] stage3_ring_sides_covered : ∀ (w : Cell), w ∈ blankRing → ∀ (s : Side), ∃ c, c ∈ stage3Anchors ∧ (tiling
    (lapIter 3 blank)).CurveConnected { cell := c, side := Side.south } { cell := w, side := s }
[S11] stage3_components_distinct : ∀ (c : Cell), c ∈ stage3Anchors → ∀ (d : Cell), d ∈ stage3Anchors → (tiling
    (lapIter 3 blank)).CurveConnected { cell := c, side := Side.south } { cell := d, side := Side.south } → c
    = d
```

| Anchor c | Cells of the loop | Relation to the origin component | Mirror partner |
|---|---|---|---|
| (1, 1) | (1,1) (0,1) (0,0) (1,0) | inner: shares (0,0) through its other arc | (1, -1) |
| (-1, 1) | (-1,1) (-2,1) (-2,0) (-1,0) | inner: shares (-1,0) | (-1, -1) |
| (-1, -1) | (-1,-1) (-2,-1) (-2,-2) (-1,-2) | inner: shares (-1,-1) | (-1, 1) |
| (1, -1) | (1,-1) (0,-1) (0,-2) (1,-2) | inner: shares (0,-1) | (1, 1) |
| (2, 0) | (2,0) (1,0) (1,-1) (2,-1) | outer: no cell of Γ₃ | itself |
| (2, 2) | (2,2) (1,2) (1,1) (2,1) | outer | (2, -2) |
| (0, 2) | (0,2) (-1,2) (-1,1) (0,1) | outer | (0, -2) |
| (-2, 2) | (-2,2) (-3,2) (-3,1) (-2,1) | outer | (-2, -2) |
| (-2, 0) | (-2,0) (-3,0) (-3,-1) (-2,-1) | outer | itself |
| (-2, -2) | (-2,-2) (-3,-2) (-3,-3) (-2,-3) | outer | (-2, 2) |
| (0, -2) | (0,-2) (-1,-2) (-1,-3) (0,-3) | outer | (0, 2) |
| (2, -2) | (2,-2) (1,-2) (1,-3) (2,-3) | outer | (2, 2) |

No candidate is the origin component ([S13]: ⟨c, south⟩ is not on Γ₃); each inner loop nevertheless
shares a core cell with it through the other arc ([S24] with [S9]), so component inequality is not
used as current-curve exclusion; no cell of an outer loop is a cell of Γ₃ ([S25]). Mirror partners:
[S16], the raw reflection `reflectHalfEdge` (Reflection.lean:55) takes the component of c to that of
`mirrorAnchor c` = (c.1, -c.2) [D7], through `connected_reflect_iff` (Reflection.lean:232) with
`stage_reflect` (ReflectionLap.lean:151) and `blank_reflInvariant` (ReflectionLap.lean:261); [S15];
[S17]: the self-mirror candidates are exactly the two meeting the mirror line. "A component newly
formed by lap 2" is neither established nor needed: the population is the set of stage-3 components
through an (OC) witness cell; nothing is claimed about when a loop came into being.

## §C The stage-3 conditions, with explicit counter-witnesses

| Anchor | (d) all-odd | (a1) visited | (a2) off Γ₃ | (b) avoids line | (c) above | (e) corner-free |
|---|---|---|---|---|---|---|
| (1, 1) | NO (0,0) | yes | NO (0,0) | yes | yes | NO (1,1) N, E |
| (-1, 1) | NO (-1,0) | yes | NO (-1,0) | yes | yes | NO (-2,1) W, N |
| (-1, -1) | NO (-1,-1) | yes | NO (-1,-1) | yes | NO | NO (-2,-2) S, W |
| (1, -1) | NO (0,-1) | yes | NO (0,-1) | yes | NO | NO (1,-2) E, S |
| (2, 0) | NO (2,0) | NO (2,0) | yes | NO | NO | yes |
| (2, 2) | NO (2,2) | NO (2,2) | yes | yes | yes | NO (1,1) N, E |
| (0, 2) | NO (0,2) | NO (0,2) | yes | yes | yes | yes |
| (-2, 2) | NO (-2,2) | NO (-2,2) | yes | yes | yes | NO (-2,1) W, N |
| (-2, 0) | NO (-3,0) | NO (-3,0) | yes | NO | NO | yes |
| (-2, -2) | NO (-3,-2) | NO (-3,-2) | yes | yes | NO | NO (-2,-2) S, W |
| (0, -2) | NO (0,-3) | NO (0,-3) | yes | yes | NO | yes |
| (2, -2) | NO (2,-2) | NO (2,-2) | yes | yes | NO | NO (1,-2) E, S |

The theorems:
- (d): [S21], the cell listed in [D9] lies on the loop and its stage-3 symbol is 0; [S20], the table
  lists every anchor.
- (a1): [S22] holds on the inner loops; [S23] fails on the outer ones at the [D9] cell (unvisited).
- (a2): [S24] fails on the inner loops at the [D9] cell, a cell of Γ₃ (`gammaCell_stage3_iff`
  (Stage3Witness.lean:40)); [S25] holds on the outer ones.
- (b): [S18], a candidate meets the line exactly when c.2 = 0; the on-line half-edge is the
  representative ⟨c, south⟩ itself (midpoint ordinate -1; `meetsLine_of_onLine` (AxisIncidence.lean:60)).
- (c): [S19], all half-edges are above the line exactly when 1 ≤ c.2. For c.2 ≤ 0 an offending
  half-edge is ⟨(c.1, c.2 - 1), north⟩, an entry of `loopHalfEdges c` in row c.2 - 1 < 0 (read from
  [D2] with [S8]; no separate theorem names it).
- (e): [S26], [S27], the corner cell lies on the loop and is visited, the two sides are adjacent
  (distinct, not opposite), and both neighbours are unvisited; [S28], [S29], the anchors (2, 0),
  (0, 2), (-2, 0), (0, -2) are corner-free.

All twelve fail (d), and each also fails (a1) or (a2): no candidate survives the stage-3 checks.
Not checked — not needed for exclusion: the third and fourth conjuncts of `StageAnchorFree` (Γ₄; the
companions attached by lap 4), for every candidate.

## §D Completeness and the verdict

Completeness. [S30]: a half-edge whose own cell is odd and off Γ₃ lies on a candidate, since
`stage3_witness_iff` (Stage3Witness.lean:84) puts the cell in the ring and [S10] covers its side.
[S31]: so does every half-edge satisfying the target, through clause (d) and the second conjunct of
`StageAnchorFree`, both at p's own cell. The exclusion does not even need the population: [S32] holds
for EVERY half-edge (p's own cell is even when it is not a ring cell, by [S5]; otherwise the even
cell of the candidate through p, by [S10], [S20], [S21], [S9]). The principal statements, printed by
the conformance run, have no hypothesis beyond the repository's definitions and [D1]–[D13]:

```
[S30] stage3_candidate_population : ∀ (p : LatticeHalfEdge), parity (lapIter 3 blank p.cell) = 1 → ¬GammaCell
    (lapIter 3 blank) p.cell → ∃ c, c ∈ stage3Anchors ∧ (tiling (lapIter 3 blank)).CurveConnected { cell := c,
    side := Side.south } p
[S31] stage3_target_population : ∀ (p : LatticeHalfEdge), AllOddCornerFreeResidual (lapIter 3 blank)
    (visitedIter 3 blank emptyVisited) p → ∃ c, c ∈ stage3Anchors ∧ (tiling (lapIter 3 blank)).CurveConnected
    { cell := c, side := Side.south } p
[S32] stage3_every_component_has_even_cell : ∀ (p : LatticeHalfEdge), ∃ w s, (tiling (lapIter 3
    blank)).CurveConnected p { cell := w, side := s } ∧ parity (lapIter 3 blank w) = 0
[S33] stage3_not_allOdd : ∀ (p : LatticeHalfEdge), ¬∀ (w : Cell) (s : Side), (tiling (lapIter 3
    blank)).CurveConnected p { cell := w, side := s } → parity (lapIter 3 blank w) = 1
[S34] stage3_candidates_not_stageAnchorFree : ∀ (c : Cell), c ∈ stage3Anchors → ¬StageAnchorFree (lapIter 3
    blank) (visitedIter 3 blank emptyVisited) { cell := c, side := Side.south }
[S35] stage3_no_allOddCornerFreeResidual : ∀ (p : LatticeHalfEdge), ¬AllOddCornerFreeResidual (lapIter 3
    blank) (visitedIter 3 blank emptyVisited) p
[S36] stage3_no_occurrence_clauses : ∀ (p : LatticeHalfEdge), ¬(StageAnchorFree (lapIter 3 blank) (visitedIter
    3 blank emptyVisited) p ∧ ¬MeetsLine (tiling (lapIter 3 blank)) p ∧ (∀ (q : LatticeHalfEdge), (tiling
    (lapIter 3 blank)).CurveConnected p q → AboveLine q) ∧ (∀ (w : Cell) (s : Side), (tiling (lapIter 3
    blank)).CurveConnected p { cell := w, side := s } → parity (lapIter 3 blank w) = 1) ∧ ∀ (w : Cell) (s :
    Side), (tiling (lapIter 3 blank)).CurveConnected p { cell := w, side := s } → ¬IsCornerCell (visitedIter 3
    blank emptyVisited) w)
[S37] no_blankResidualOccurrence_three : ∀ (p : LatticeHalfEdge), ¬BlankResidualOccurrence 3 p
[S38] no_blankResidualOccurrence_one : ∀ (p : LatticeHalfEdge), ¬BlankResidualOccurrence 1 p
```

Verdict B: [S35], [S36] and [S37] are proved from [S33]; the excluding condition is (d) alone. [S34]
excludes every candidate a second time, through the stage-3 conjuncts of (a). Paper remark (not a
fixed statement): since `StageAnchorFree` depends only on the component, [S31] and [S34] give a
second refutation of the target, ending at clause (a). It is not an exclusion by (a) alone: [S31]
places p on a candidate through clause (d) and the second conjunct of (a) at p's own cell. Whether
(a) alone excludes every half-edge at stage 3 is not among the fixed statements and is not claimed.

Beyond the commission's list: [S14], and [S38], which uses (d) and the second conjunct of (a) at
p's own cell at stage 1, where an odd cell is a core cell on Γ₁ (`lapIter_one_blank`
(BlankEarlyStages.lean:196), `visitCount_blankStage1` (BlankEarlyStages.lean:110), `gammaCell_iff`
(Companions.lean:43)). [S36] is [S35] with the clauses written out.

Index of the new declarations. `AllLeftLoops.lean`: [D1] `allLeftOrbits` (AllLeftLoops.lean:26),
[S1] `allLeft_connected_iff` (AllLeftLoops.lean:32). `Stage3Components.lean`: [D2] `loopHalfEdges`
(Stage3Components.lean:45), [D3] `loopCells` (Stage3Components.lean:50), [D4] `stage3InnerAnchors`
(Stage3Components.lean:53), [D5] `stage3OuterAnchors` (Stage3Components.lean:56), [D6]
`stage3Anchors` (Stage3Components.lean:59), [D7] `mirrorAnchor` (Stage3Components.lean:62), [D8]
`stage3Corners` (Stage3Components.lean:65), [D9] `stage3EvenCells` (Stage3Components.lean:68), [D10]
`stage3CornerCells` (Stage3Components.lean:74), [D11] `stage3CornerFreeAnchors`
(Stage3Components.lean:81), [S2] `tiling_stage3_eq_allLeft` (Stage3Components.lean:84), [S3]
`stage3_connected_iff` (Stage3Components.lean:96), [S4] `visitedIter_three_blank`
(Stage3Components.lean:101), [S5] `stage3_odd_iff` (Stage3Components.lean:126), [S6]
`stage3_corner_iff` (Stage3Components.lean:137), [S7] `stage3_loop_orbits` (Stage3Components.lean:156),
[S8] `stage3_component_iff` (Stage3Components.lean:160), [S9] `stage3_component_cells`
(Stage3Components.lean:165), [S10] `stage3_ring_sides_covered` (Stage3Components.lean:179), [S11]
`stage3_components_distinct` (Stage3Components.lean:189), [S12] `stage3_components_meet_ring`
(Stage3Components.lean:196), [S13] `stage3_components_not_origin` (Stage3Components.lean:200), [S14]
`stage3Anchors_length` (Stage3Components.lean:206), [S15] `stage3_mirror_anchor_mem`
(Stage3Components.lean:210), [S16] `stage3_mirror_component` (Stage3Components.lean:214), [S17]
`stage3_self_mirror_iff` (Stage3Components.lean:230), [S18] `stage3_meetsLine_iff`
(Stage3Components.lean:242), [S19] `stage3_aboveLine_iff` (Stage3Components.lean:254), [S20]
`stage3_evenCells_anchors` (Stage3Components.lean:265), [S21] `stage3_component_even_cell`
(Stage3Components.lean:269), [S22] `stage3_inner_visited` (Stage3Components.lean:276), [S23]
`stage3_outer_unvisited_cell` (Stage3Components.lean:282), [S24] `stage3_inner_gamma_cell`
(Stage3Components.lean:289), [S25] `stage3_outer_off_gamma` (Stage3Components.lean:295), [S26]
`stage3_component_corner` (Stage3Components.lean:302), [S27] `stage3_component_corner_isCorner`
(Stage3Components.lean:315), [S28] `stage3_corner_classified` (Stage3Components.lean:321), [S29]
`stage3_cornerFree` (Stage3Components.lean:325). `Stage3ResidualTarget.lean`: [D12]
`AllOddCornerFreeResidual` (Stage3ResidualTarget.lean:33), [D13] `BlankResidualOccurrence`
(Stage3ResidualTarget.lean:41), [S30] `stage3_candidate_population` (Stage3ResidualTarget.lean:45),
[S31] `stage3_target_population` (Stage3ResidualTarget.lean:53), [S32]
`stage3_every_component_has_even_cell` (Stage3ResidualTarget.lean:60), [S33] `stage3_not_allOdd`
(Stage3ResidualTarget.lean:79), [S34] `stage3_candidates_not_stageAnchorFree`
(Stage3ResidualTarget.lean:86), [S35] `stage3_no_allOddCornerFreeResidual`
(Stage3ResidualTarget.lean:101), [S36] `stage3_no_occurrence_clauses` (Stage3ResidualTarget.lean:107),
[S37] `no_blankResidualOccurrence_three` (Stage3ResidualTarget.lean:112), [S38]
`no_blankResidualOccurrence_one` (Stage3ResidualTarget.lean:119).

## §E Lookahead

Neither lookahead conjunct of `StageAnchorFree` (`¬ GammaCell (lapSymbols σ₃) w`, `¬ CompanionCell
(lapSymbols σ₃) w`) was evaluated or used, and no statement of this milestone is about either: they
occur only inside `StageAnchorFree`, as part of the target. No general theorem was needed to
discharge one: the exclusion is complete at stage 3. No next-curve or companion obligation remains.
The scope scan confirms that no module mentions `lapSymbols`, `CompanionCell`, `OnCompanion` or
`Exchanged` outside comments, that `StageAnchorFree` occurs only in `Stage3ResidualTarget.lean`, and
that no `.2.2` projection occurs there; only the first two conjuncts are ever projected.

## §F The earlier reports' (OC) status

Superseded on one point:
- docs/m6_odd_cell_occurrence_report.md, line 5 (Status): "(OC) is OPEN, neither proved nor refuted";
- docs/m6_all_odd_residual_occurrence_report.md, lines 15–17 (Status): the first unsupported
  implication is (OC), "whose status is OPEN"; §4, line 306: "Status: OPEN, decided by no source
  read."; the O10 row of its hypothesis table, line 348, ends "PD; (OC) OPEN"; §5, line 326,
  recommends "decide (OC), equivalently (DG)".

docs/m6_stage3_oc_witness_report.md (commit 84de24ee) settled (OC) for the blank history:
`blank_odd_cell_off_origin_curve` (Stage3Witness.lean:80), first at stage 3
(`no_odd_cell_off_origin_curve_before_stage3` (Stage3Witness.lean:96)), the stage-3 witnesses being
exactly the ring cells (`stage3_witness_iff` (Stage3Witness.lean:84)). Nothing else in the two
earlier reports is revised here, and their text is unchanged. What this milestone adds: the stage-3
(OC) witnesses lie on exactly the twelve candidates, none of which is all-odd, so at the odd return 3
(OC) holds and the residual target fails. This is a kernel-checked instance, at one stage, of the gap
that the occurrence report records as "(OC) is WEAKER than the target" (line 304): an (OC) witness
does not yield the target there. Its deduction O10 (the target implies (OC)) is neither used nor
affected.

## §G The evaluation boundary used

Only stages 0–3 of the blank history were evaluated. In the modules `lapIter` occurs with the numerals
1, 2, 3 and `visitedIter` with 2, 3 ([D13] has a variable index, instantiated at 1 and 3 by [S38] and
[S37]); the fields are reached only through the reviewed identities, `visitedIter 3` through
`visitedIter_succ'` at k = 2, i.e. `lapVisited` of the STAGE-2 field; `lapSymbols` does not occur;
the frozen stage-3 tiling is evaluated only as `allLeft`, through [S2]. Besides rewriting with
reviewed theorems and elementary tactics, the only evaluating tactic is plain `decide` on closed terms:
no `set_option`, `rfl`, `simp`, `omega`, `decide +kernel` or `native_decide`. Definitions are also
unfolded without `decide`: by `show` (`tiling`, `allLeft` and `blankStage3` in [S2], `lapVisited` in
[S4], `blankStage3` in [S5]) and where a term is used at an unfolded type: `OnGamma` ([S13]),
`OnMirrorLine` and `MeetsLine` ([S17], [S18]), `AboveLine` ([S19]), [D1] ([S1]), [D6] ([S34]),
`blankStage1` ([S38]), [D12], [D13], the framework's `CurveConnected` (with its `curveGraph`, whose
segment matching is `externalMatching`, that is `cross`), and `StageAnchorFree` ([S31], [S34],
[S38]). Applied to a cell, a side and a connection, a hypothesis `StageAnchorFree σ V p` has the
four conjuncts as its type; two of them name `lapSymbols σ` (for σ₃, the field of stage 4) as a
term. Only the first two conjuncts are projected (`.1`, `.2.1`), and no such term is reduced or
evaluated: no field beyond stage 3 is evaluated. Every tactic `decide` (36 source occurrences),
with its goal:
- [S1] (twice): `0 < 4`, the positivity of the period.
- [S2] (twice): `rotorOf 1 = Rotor.left`; `rotorOf 0 = Rotor.left`.
- [S5] (twice): `parity 1 = 1`; `¬ parity 0 = 1`.
- [S6] (twice): the corner equivalence on the sixteen cells of `blankCore ++ blankRing`, with V₃ in the
  Boolean presentation `decide (y ∈ blankCore ∨ y ∈ blankRing)` (proved equal to V₃ from [S4]);
  `∀ y ∈ stage3Corners, y ∈ blankCore ++ blankRing`.
- [S7]: the whole statement (Q of `allLeft`, four iterates, at the twelve south half-edges and their
  crossing partners).
- [S9] (twice): every listed half-edge has its cell in `loopCells c`; every loop cell carries a side in
  the loop's list (over the anchors).
- [S10] (twice): `s ∈ [north, east, south, west]` (after `cases s`, four goals); every side of every
  ring cell is in the list of some anchor.
- [S11]: `⟨d, south⟩ ∈ loopHalfEdges c → c = d` over the anchors.
- [S12], [S14], [S15], [S20], [S28]: the whole statement.
- [S13]: no anchor's south half-edge is in `allLeftOrbits axisEdge` (Q of `allLeft` at the axis edge).
- [S16]: `reflectHalfEdge ⟨c, south⟩ ∈ loopHalfEdges (mirrorAnchor c)` over the anchors.
- [S17] (twice), [S18] (twice): over the anchors and their lists, the midpoint ordinate -1 against
  `mirrorAnchor c = c` or `c.2 = 0`.
- [S19] (twice): the rows of the listed half-edges against `1 ≤ c.2`.
- [S21]: each [D9] cell lies on its loop and `parity (blankStage3 _) = 0`.
- [S22]–[S25], [S29]: membership of the listed cells in `blankCore`, `blankRing` or `stage3Corners`.
- [S26]: the whole statement, after V₃ is rewritten to its Boolean presentation.
- [S33]: `¬ (0 : Parity) = 1`; [S38]: `¬ parity 0 = 1`.

Scratch `#eval` occurs only in the agent's blind evaluation `own_eval.lean` (round R1 failed, F1; R2),
on the frozen stage-3 tiling `tiling blankStage3` (no symbol update), `allLeft`, `blankStage3`, the
explicit lists, `cross`, `midpoint`, `reflectHalfEdge`, `neighbour` and the agent's explicit formula
for V₃ (core or ring, derived by hand from the reviewed identities): E1 the agreement of the stage-3
tiling with `allLeft` on [-6, 5]²; E2 period 4 at the 48 ring half-edges and their partners; E3 the
disjointness of the two orbits; E4–E6 the deduplicated components, their half-edges and cells; E7 the
symbols of their cells; E8–E9 the per-component checks and offending cells; E10 the mirror images;
E11–E12 the origin component and the shared cells; E13–E15 V₃, its corner cells and their absent side
pairs on [-6, 5]²; E16 the component of each ring half-edge. No `lapIter`, `visitedIter`,
`visitCount` or `lapSymbols` (all four noncomputable) and no term of the walker was evaluated. The
other scratch Lean runs contain no `#eval`: `#check` and `#print` probes, combined drafts, tail
probes, the dry statements and audit, the conformance and negative-control files, the footprint
probe. Negative controls N2 and N3 make the elaborator compare stage indices 3 with 1 and 3 with 2
(failing unifications of terms of stage ≤ 3). The text copy of the scope-scan control NC1 names the
stage after 3; it was scanned as text and never compiled (the orchestrating session checked every
`lake` and `lean` invocation of the transcript). As far as the agent's logs and that transcript
show, the agent evaluated nothing beyond stage 3 and no lookahead clause.

The orchestrating session's scratch runs, inside the same boundary and none of them evidence:
before the launch, the 38 fixed statements elaborated as propositions, and `decide` closed their
closed shapes on scratch copies of the definitions and a Boolean presentation of the expected V₃;
at review, the checks listed at the end of Verification. None of these runs forms a field of a
stage beyond 3, applies the lap of the stage-3 field or evaluates a lookahead conjunct. Its
reasoning before the record is disclosed under Incidents.

## §H What is not claimed, and the precise remaining question

In the commission's words, "Failure at stage 3 does not exclude occurrence at a later return."
NOT CLAIMED:
- any statement about a stage beyond 3, or about a return other than 1 and 3;
- anything about Γ₄ or about the companions attached by lap 4;
- that any candidate was newly formed by lap 2;
- a search for another occurrence, an empirical run, a certified twin or its reachability, an actual
  collision, `OddBlankReturnDataInjective`, determination on R, extraction, transducer changes or
  Addendum 4.

The precise remaining question: whether `BlankResidualOccurrence r p` holds for some odd return
r ≥ 5 of the blank history and some half-edge p. This milestone excludes r = 3 ([S37]) and r = 1
([S38]) and evaluates nothing beyond stage 3.

## Verification

The verifier, ONE invocation V1 (2026-11-18 00:22:39–00:25:25,
`EVIDENCE=docs/m6_stage3_residual_components_evidence`):
- exit 0; last line `verify_parity: PASS`; 0 lines with warning or error;
- 219 `Compiled` lines; "Proof-source scan passed for 221 Lean files";
- signatures 6,301 → 6,352; kernel records 11,030 → 11,082;
- "Preserved all 548 baseline named signatures and 1198 kernel dependency records."

The baseline counts were derived from docs/m6_stage3_oc_witness_evidence. New kernel records, 52, by
kind: the 51 declarations, and one abstracted proof term of [D12],
`AllOddCornerFreeResidual._proof_1 : NeZero (1 + 1)` (`Nat.instNeZeroSucc`, the Prop-valued instance
behind the `Fin 2` literal `1` of `parity (σ w) = 1` in the fixed text; [propext]; the kind of the
earlier `blankStage1._proof_2`). No matcher, equation, simp or `decide` auxiliary, and no new record
of an existing name. Kernel footprint of the 51 names: all within {propext, Classical.choice,
Quot.sound} (none 12, propext 2, propext + Quot.sound 4, all three 33).

Inclusion check: ALL INCLUSION CHECKS PASSED: all 6,301 prior signatures present and unchanged; added
= the 51 (AllLeftLoops 1 definition and 1 theorem, Stage3Components 10 and 28, Stage3ResidualTarget 2
and 9); all 11,030 prior records identical; failure test (one existing record line altered): exit 1.
Conformance: 38 statements and 13 definitions, exit 0, no diagnostic. The Lean-level negative controls
N1–N14 (the sealed note's list) each fail with exactly one type mismatch. Scope scan: PASS on (a)–(e);
its negative controls NC1–NC4 each exit 1, for the intended reason ((b) and (c); (c) and (d); (e);
(b)).

Preservation:
- The 88 tracked directories under docs (87 `*_evidence` and the scratch-proof archive, 4,370 files)
  are byte-identical before (00:15:35, checked 00:15:50) and after (00:26:00–00:26:06): 4,370 OK
  against the agent's list and against the orchestrating session's; 65 of them, 686 files, are
  protected by the edited verifier.
- The author's 1,514 untracked files are identical.
- Of the 4,952 tracked baseline files exactly three differ: `All.lean`, `verify_parity.sh` and
  `TheoremStatements.lean`.
- Refusal rehearsal on a scratch replica: 78 ok, 0 failed (1 + 7 + 64 + 5 refusals and the control).
- The root `scripts/verify.sh` on a fresh scratch replica (00:31:35–00:32:22): exit 0, output
  identical to the preserved original (738 declarations, 36 Lean files, 1,552 audited, 548/1198
  preserved), and its three regenerated files identical to the tracked copies.

Every compile round of the agent (Lean elaboration runs, the two builds, the verifier and the
`verify.sh` replica) is listed with its time and outcome in `compile_rounds.txt`: 24 entries, the
intended failures (deliberate failing examples, tail probes, negative controls) marked. The
verifier ran once in the repository (V1); the refusal rehearsal ran a copy of it in a scratch
replica with stub tools.

Failures and fixes of Phase A:
- F1 23:50:12: the agent's scratch evaluation helper was ill-typed; fixed; rerun clean.
- F2 00:08:50: the word `instance` twice in docstrings of `Stage3ResidualTarget.lean`; reworded,
  re-placed, rebuilt, re-probed; pre-checks rerun.
- F3 00:20:06: linter warnings in the agent's dry conformance file (unused binder names); fixed with
  `_` binders and arrow types; rerun clean.
- F4 00:28:27: an inexact start time in a generated status file; corrected before it was copied.
- F5 00:31:02: copying `.lake/build` into the `verify.sh` replica failed (no parent directory); the
  directory was created and the copy rerun.
Notes N1–N6 of `failures_and_reruns.txt` record corrections of times in the agent's own logs and in
one record header, each made before use.

Re-checked by the orchestrating session with its own commands (2026-11-18 00:46–01:03), before this
report was placed:
- its own conformance file, generated from the fixed statements: the 38 statements and the 13
  definitions against the placed modules, exit 0, no diagnostic; `#print axioms` for the 51 names:
  none 12, propext 2, propext + Quot.sound 4, all three 33;
- twenty mutated statements of its own (among them the negation of [S35] removed, the indices of
  [S37] and [S38] exchanged, the ring alone in [S4], odd cells in [S21] and [S32]): each fails with
  one type mismatch;
- the printed statements against its statements-only probe, and [D1]–[D13] in the source against
  the fixed text: identical;
- its own inclusion check (6,301 prior signatures and 11,030 prior records unchanged; 51 and 52
  added, every record attributed, all within the three axioms) and its hash lists taken before the
  launch (exactly the three named tracked files differ; the 4,370 archive files and the author's
  1,514 untracked files unchanged);
- `lake build --no-build TurmiteLean.Parity.All` (all targets up to date) and each new module
  compiled once more, with no output;
- the three modules, the agent's blind classification and its scratch evaluation file, read in
  full (its twelve components and condition table agree with the orchestrating session's own); the
  quotations, citations and counts of this report against the files.

Not rerun by it: the verifier (run once, by the agent), the refusal rehearsal, the `verify.sh`
replica and the scope scan with its controls; it read their outputs in the evidence directory.

## Edits to existing files

Exactly three existing files changed:
- `TurmiteLean/Parity/All.lean`: three imports appended (215 → 218 lines).
- `scripts/verify_parity.sh`: four edits (numstat 5/4; 158 → 159 lines). They extend the header
  milestone list and the header archive list, add `docs/m6_stage3_oc_witness_evidence` to the
  `historical` list (now 65 entries), and add the three modules to the compile loop (219 entries).
- `scripts/parity/TheoremStatements.lean`: regenerated by the verifier (+51 lines).

New files: the three modules (`AllLeftLoops.lean` 54 lines, importing `TurmiteLean.Parity.FiniteSupport`,
transitive closure 28 modules; `Stage3Components.lean` 330 lines, importing AllLeftLoops,
Stage3Witness, CornerCells, AxisIncidence and ReflectionLap, closure 50; `Stage3ResidualTarget.lean`
135 lines, importing Stage3Components and ComponentToggle, closure 55; none imports
`TurmiteLean.Parity.All`) and the evidence directory (33 files at the end of Phase A; Phase B adds
`citation_check.py` and `citation_check_output.txt` and appends to `failures_and_reruns.txt`). Beyond
the brief's list it holds the mechanical reconciliation (`reconcile.py`, `reconcile_output.txt`) and
the blind scratch evaluation (`own_eval.lean.txt`, `own_eval_output.txt`). The record
`docs/m6_stage3_residual_components_instruction_verbatim.md` was placed by the orchestrating session
and not modified. No earlier report was edited.

## Incidents

The orchestrating session (written by it):
- The commission was pasted at 23:20:23 (2026-11-17) and first read at 23:22:06. HEAD was the
  expected baseline `84de24ee` on `lean/m6-stage3-oc-witness-2026-11-17`, with the author's 17
  untracked entries and nothing else. The branch was created at 23:23:55 and the record placed at
  23:25:02, before any Lean source, report or evidence file was opened for this milestone.
- An ordering deviation, in its reasoning only: on first reading the commission, before the record
  was placed, it worked out from the previous milestone's results the stage-3 tiling, the twelve
  components and the verdict it expected. The commission asks for the record before proof work. No
  command was run and no file opened for that step, which stayed inside stages 0–3; the record's
  header discloses it.
- A scratch incident: extracting the commission overwrote its scratch copy of an earlier
  commission's text, which it restored from a durable copy. No repository file was involved.
- The first round of its shape probe failed on one false line of its own (that no anchor is a core
  cell; (-1, -1) is one); no fixed statement was affected.
- Its brief withheld its classification and the verdict it expected but named the module
  `AllLeftLoops.lean`, so the agent's first pass was blind to the statement texts, the anchors, the
  tables and the verdict, and not to the all-left form of the tiling.
- Its inadmissible stage-4 step of the previous milestone (disclosed there) was not given to the
  agent and is used nowhere.
- Its changes to the returned text. One correction: in §D the returned text said that [S31] and
  [S34] exclude the target through (a) alone; [S31] uses clause (d). Otherwise wording and
  additions: the title (the brief's own title had 114 characters against its limit of 110); the
  opening and the end of the Status; the first sentence of §E; in §G the sentences on definitional
  unfolding, on the transcript and on its own scratch runs; in Verification a pointer to
  `compile_rounds.txt` in place of the chronological list of attempts, and the last part; this
  section.
- The version of this report placed at 01:03 gave in §G an incomplete list of the definitions
  unfolded without `decide`: it omitted `StageAnchorFree`, [D1], [D6], `blankStage1` and the
  framework's `CurveConnected`. The agent found this on its re-reading and handed back at 01:13
  without staging anything; that paragraph now follows the agent's proposal. Two sentences of
  this section were made exact at its suggestion (the time of the hashing; where the verifier ran).

The agent (its own disclosure, confirmed from the transcript):
- The blind classification was hashed and made read-only at 23:53:22, before the sealed
  directory was first named at 23:53:33. The brief had named the three modules (one about the
  all-left configuration), the verdict options and the commission's all-oddness example; the
  docstring of `blankStage3` says that every rotor is `left`. Its mechanical comparison with the
  fixed statements and the sealed note agreed on 212 of 212 items.
- A rule breach it noticed: two copies into the evidence directory (`statement_conformance.lean.txt`
  and `existing_verify_sh_output.txt`) shared their command with an edit of its own scratch logs,
  against the brief's "alone in its command"; it verified both byte-identical by `cmp`.
- The tools of the previous milestone were read when adapted, not all at step 2 of the brief.

The orchestrating session's audit of the agent's Phase A transcript (two scripted passes over the
submitted commands; 248 tool calls):
- A rule breach the agent did not report: 35 of its 174 messages with tool calls carried more than
  one call (109 calls: 49 Read, 52 Bash, 4 Write, 4 Edit), against the brief's rule of one call per
  message; all 37 copies into the repository were sent in ten such messages. No effect on the
  result was found: every Bash command began with the `cd` into the repository, each of the 35
  copied files is byte-identical to its scratch source, and the build is up to date with the
  placed sources.
- Otherwise as the brief required: git read-only and in the `-C` form; `python3 -I` only; `lake` and
  `lean` run from the repository, except `lean --version` and `verify.sh` inside a subshell in the
  scratch replica; the verifier run once in the repository (the refusal rehearsal ran a copy in a
  scratch replica with stub tools); writes into the repository only by those copies, besides what
  the verifier itself writes and the ignored `.lake` build directory; no tool input names a path in
  either protected reference tree; the report text written to no file.

## Attribution

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the
orchestrating Claude Fable 5.2 session.
