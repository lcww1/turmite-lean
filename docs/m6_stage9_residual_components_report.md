# The all-odd, corner-free residual target at stage 9 of the blank history (m6-stage9-residual-components)

**Status.** Verdict **B. No occurrence at stage 9.** No half-edge p satisfies `BlankResidualOccurrence 9 p`
([S17]), by the commission's simple complete exclusion: every stage-9 odd cell lies on Γ₉ ([S15]). For
EVERY p, clause (d) at p's own cell makes that cell odd and the second conjunct of `StageAnchorFree` there
puts it off Γ₉ (the reviewed `allOddCornerFreeResidual_own_cell` (Stage5ResidualTarget.lean:68)); the two
cannot both hold ([S16]). The candidate population is empty, no component is classified, and stage 10 was
not constructed. Not checked—not needed for exclusion: the two conjuncts of `StageAnchorFree` about the
field after lap 9. With the reviewed lower bound 9 ≤ r, any occurrence has 11 ≤ r ([S18]): a lower bound,
not evidence that one exists. Every fixed statement ([D1]–[D4], [S1]–[S18], inserted by script into two
new modules) closed exactly as stated; no helper lemma was added. PROVED (kernel-checked) means verified
by the single verifier run V1 (20:05:54–20:08:42, exit 0, `verify_parity: PASS`); times GMT, 2026-11-18.

## §A The target

From `AllOddCornerFreeResidual` (Stage3ResidualTarget.lean:33) and `BlankResidualOccurrence`
(Stage3ResidualTarget.lean:41), verbatim, with σ₉ = `lapIter` (Transport.lean:57) 9 `blank`
(Returns.lean:44) and V₉ = `visitedIter` (Transport.lean:61) 9 blank `emptyVisited` (Returns.lean:51):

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

(a)–(e) are its conjuncts, in this order; K(p) is the set of half-edges curve-connected to p in the tiling
of σ₉. `StageAnchorFree` (ComponentToggle.lean:346) asks of every cell w of K(p): (1) `V₉ w = true` and
(2) `¬ GammaCell σ₉ w`, off Γ₉ through either arc (`GammaCell` (Companions.lean:38)): stage-9 conjuncts;
(3) `¬ GammaCell (lapSymbols σ₉) w`, off Γ₁₀, and (4) `¬ CompanionCell (lapSymbols σ₉) w`, off the
companions attached by lap 10 (`CompanionCell` (Companions.lean:41)): they refer to stage 10. (b)
`MeetsLine` (AxisIncidence.lean:48), (c) `AboveLine` (AxisEdges.lean:219), (d) and (e) `IsCornerCell`
(CornerCells.lean:28) are stage-9 clauses.

## §B The authentic stage-8 and stage-9 data

Lap 7 (reviewed): σ₇ is `blankStage7` (BlankStage67.lean:39) by `lapIter_seven_blank`
(BlankStage67.lean:103); its complete first directed period has length 4 (`exists_lap_blankStage7`
(BlankStage67.lean:111)); its visit counts are 1 on `blankCore` (BlankEarlyStages.lean:37), 0 elsewhere
(`visitCount_blankStage7` (BlankStage67.lean:115)). Stage 8: [S1] gives `lapSymbols` (Lap.lean:84) of
σ₇ = [D3] (1 + 1 = 2 on the core, 2 + 0 = 2 on `blankRing` (BlankEarlyStages.lean:40), 0 + 0 elsewhere;
closed `Fin 4` arithmetic) and [S2] `lapIter 8 blank` = [D3], through `lapIter_succ'` (Returns.lean:112).

Lap 8: the frozen `itinerary` (Itinerary.lean:30) of [D3] at indices 0–4 is [D2] `blankEastTrace`, i.e.
(0, 0) south, (1, 0) west, (1, −1) north, (0, −1) east, followed by the axis edge ([S3]); closure, the
first-return property over 1..3 (minimality) and `exists_lap_of_first_return` (LapTrace.lean:37) give the
complete first directed period, of length 4 ([S4]); [S5] gives the visit count of every cell through
`visitCount_eq_count_of_first_return` (LapTrace.lean:42): 1 on [D1] `blankEast` = (0, 0), (1, 0),
(1, −1), (0, −1), 0 elsewhere. Remark: [D2] is not the stage-7 loop `blankCoreTrace`.

Stage 9: [S6] gives `lapSymbols` of [D3] = [D4] (2 + 1 = 3 on `blankEast`, 2 + 0 = 2 on the other twelve
block cells, 0 + 0 elsewhere) and [S7] `lapIter 9 blank` = [D4]. The FROZEN stage-9 itinerary at indices
0–4 is again `blankEastTrace` closed at the axis edge ([S8]): the complete first directed period has
length 4 ([S9]); the visit counts are [S10] (1 on `blankEast`, 0 elsewhere); no stage-9 symbol is updated.
Visited sets, through the reviewed update `visitedIter_succ'` (Returns.lean:117) and `lapVisited`
(Lap.lean:88) from V₇ = core ∪ ring (`visitedIter_seven_blank` (BlankStage67.lean:148)) and the visit
counts of laps 7 and 8, not from the symbol support: V₈ = V₉ = core ∪ ring ([S11], [S12]). Below, east =
`blankEast`, core = `blankCore`, ring = `blankRing`, block = core ∪ ring = [−2, 1] × [−2, 1].

| stage | field (0 at every other cell) | frozen period | visit counts (0 elsewhere) | visited set |
|---|---|---|---|---|
| 7 (reviewed, cited above) | 1 core, 2 ring | 4 | 1 core | core ∪ ring |
| 8 | [D3]: 2 on the block; [S1], [S2] | 4 ([S3], [S4]) | 1 east ([S5]) | core ∪ ring ([S11]) |
| 9 | [D4]: 3 east, 2 rest of block; [S6], [S7] | 4 ([S8], [S9]) | 1 east ([S10]) | core ∪ ring ([S12]) |

## §C The stage-9 checks

Frozen stage-9 geometry ([S8]–[S10]): the directed period of Γ₉ is the loop `blankEastTrace` around the
lattice vertex (1/2, −1/2). [S13]: the stage-9 odd cells are exactly the four cells of `blankEast` (symbol
3; the other block cells carry 2, every other cell 0). [S14]: the cells of Γ₉, through either arc, are
exactly the cells of `blankEast` (`gammaCell_iff` (Companions.lean:43) and [S10]); `GammaCell` asks for
SOME side on the origin component; nothing is claimed about the component of a cell's other arc.
The simple complete exclusion is [S15]: every stage-9 odd cell is a cell of Γ₉. It covers every half-edge,
as p's own cell belongs to K(p) (reflexivity): by the reviewed `allOddCornerFreeResidual_own_cell` the
target needs that cell odd and off Γ₉; [S16] is the resulting cellwise exclusion (component inequality is
not used). It replaces the population analysis: the components incident to a stage-9 odd cell off Γ₉ form
an empty set by [S15]. Candidate completeness, if classification was needed: classification was not needed.

| condition of the target at p (cells of K(p)) | status at stage 9 | by |
|---|---|---|
| (a) 1: every cell visited (V₉) | not checked—not needed for exclusion | (V₉ itself: [S12]) |
| (a) 2: no cell a cell of Γ₉ | USED at p's own cell: fails there whenever (d) holds there | [S15], [S16] |
| (a) 3: off Γ₁₀ | not checked—not needed for exclusion; stage 10 not constructed | — |
| (a) 4: off the companions attached by lap 10 | not checked—not needed for exclusion | — |
| (b) mirror-line avoidance, `MeetsLine` | not checked—not needed for exclusion | — |
| (c) the upper half-plane, `AboveLine` | not checked—not needed for exclusion | — |
| (d) odd parity at every component cell | USED at p's own cell | [S13] |
| (e) corner-freeness, `IsCornerCell` | not checked—not needed for exclusion | — |

No condition marked as not checked is presented as true or false. Counter-witness, for EVERY half-edge p:
p's own cell, a cell of K(p) since p is curve-connected to itself. Off `blankEast` its stage-9 symbol is
even, so (d) fails there ([S13]); on `blankEast` it is a cell of Γ₉ ([S14]), so conjunct (a) 2 fails
there. The kernel-checked failure statement is [S16]. Remark, not used by the verdict: V₉ (core ∪ ring)
is larger than the set of Γ₉ cells, so conjuncts (a) 1 and (a) 2 alone do not clash at every own cell.

## §D The verdict

Printed by the conformance run; no hypothesis beyond the repository's definitions and [D1]–[D4]:
```
[S13] stage9_odd_iff : ∀ (x : Cell), parity (lapIter 9 blank x) = 1 ↔ x ∈ blankEast
[S14] gammaCell_stage9_iff : ∀ (x : Cell), GammaCell (lapIter 9 blank) x ↔ x ∈ blankEast
[S15] no_odd_cell_off_origin_curve_stage9 : ∀ (w : Cell), parity (lapIter 9 blank w) = 1 → GammaCell (lapIter
    9 blank) w
[S16] stage9_no_allOddCornerFreeResidual : ∀ (p : LatticeHalfEdge), ¬AllOddCornerFreeResidual (lapIter 9
    blank) (visitedIter 9 blank emptyVisited) p
[S17] no_blankResidualOccurrence_nine : ∀ (p : LatticeHalfEdge), ¬BlankResidualOccurrence 9 p
[S18] blankResidualOccurrence_lower_bound_eleven : ∀ (r : Nat) (p : LatticeHalfEdge), BlankResidualOccurrence
    r p → 11 ≤ r
```
[S2] and [S7] read `lapIter 8 blank = blankStage8` and `lapIter 9 blank = blankStage9`. [S16] applies the
reviewed `allOddCornerFreeResidual_own_cell` and [S15]; [S17] applies [S16]. [S18] combines [S17] with the
reviewed `blankResidualOccurrence_lower_bound_nine` (Stage7ResidualTarget.lean:76) (9 ≤ r, resting on the
reviewed exclusions at the returns 1, 3, 5 and 7): r is odd, 9 ≤ r and r ≠ 9. Its proof is arithmetic on r
with [S17] and that bound: a lower bound on where an occurrence could be, not evidence that one exists; it
authorises no evaluation of stage 11. The commission states the negative target; it is [S17]. The others
were fixed by the orchestrating session: [D1]–[D4] and [S1]–[S12] for the authentic data of §4,
[S13]–[S16] for the simple exclusion of §5, [S18] for the symbolic lower bound that §7 allows.

Index of the new declarations (label, name, line; checked by the session's script, 22 of 22):
BlankStage89.lean — [D1] blankEast 42, [D2] blankEastTrace 46, [D3] blankStage8 49, [D4] blankStage9 53, [S1]
lapSymbols_blankStage7 57, [S2] lapIter_eight_blank 75, [S3] itinerary_blankStage8_trace 80, [S4]
exists_lap_blankStage8 83, [S5] visitCount_blankStage8 87, [S6] lapSymbols_blankStage8 100, [S7]
lapIter_nine_blank 123, [S8] itinerary_blankStage9_trace 128, [S9] exists_lap_blankStage9 131, [S10]
visitCount_blankStage9 135, [S11] visitedIter_eight_blank 148, [S12] visitedIter_nine_blank 164;
Stage9ResidualTarget.lean — [S13] stage9_odd_iff 32, [S14] gammaCell_stage9_iff 52, [S15]
no_odd_cell_off_origin_curve_stage9 62, [S16] stage9_no_allOddCornerFreeResidual 68, [S17]
no_blankResidualOccurrence_nine 74, [S18] blankResidualOccurrence_lower_bound_eleven 81.

## §E Stage 10 and the lookahead clauses

Stage 10 was not needed and not constructed: no candidate survives the stage-9 checks, so the commission's
§6 did not apply. No new module, probe or scratch file of either party evaluates anything about stage 10
(§F says what that statement rests on, and that what the existing modules evaluate was not inspected).
The conjuncts `¬ GammaCell (lapSymbols σ₉) w` and `¬ CompanionCell (lapSymbols σ₉) w`: not checked—not
needed for exclusion. They occur only inside `StageAnchorFree`, as part of the target.

## §F The evaluation boundary used

In the modules, stages ≤ 9: the fields `blankStage7` (reviewed), [D3] and [D4], the lists [D1], [D2],
`blankCore`, `blankRing`. `lapSymbols` occurs only in BlankStage89.lean, applied to `blankStage7` and [D3]
(through `congrArg`, to `lapIter 7 blank`, `lapIter 8 blank`), never to [D4] or `lapIter 9 blank`;
`lapIter`, `visitedIter` occur with the indices 7, 8, 9 only (in [S18] `lapIter r blank` occurs only inside
`BlankResidualOccurrence r p`, r a variable); `lapIter_succ'`, `visitedIter_succ'` take 7 and 8 only. The
stage-9 itinerary is evaluated FROZEN. From evaluation_sites.txt, site by site:
- Plain `decide` on closed terms, 33 occurrences: [S3], [S8] the whole trace (indices 0–4); [S4], [S9]
  three each (0 < 4, closure, first return); [S5], [S10] six each (the counting lemma's four premises, the
  list counts and memberships); [S1] three `Fin 4` sums; [S6] one fact over `blankEast` (symbol + 1 = 3)
  and three sums; [S12] one (`blankEast` inside core ∪ ring); [S13] four parities; [S18] one
  (`∀ m : Nat, m < 11 → 9 ≤ m → m % 2 = 1 → m = 9`). Two further `decide` are not tactics: the Bool of
  `lapVisited`, written out in `show` in [S11] and [S12].
- `show` unfolds a goal definitionally in seven lines ([S1] and [S6] twice each, [S11], [S12], [S13]);
  `subst` substitutes r := 9 in [S18]. No `set_option` occurs (no necessity probe was needed); no
  `unfold`, `simp`, `omega`, `rfl`, `decide +kernel`, `#eval` or `#reduce` occurs in the modules.
- Target-typed hypotheses (the unreduced future terms occur in these types only): in [S16] h is passed
  whole to the reviewed `allOddCornerFreeResidual_own_cell` and its result (parity, ¬ GammaCell) is
  destructured; in [S17] h is destructured as `⟨_, hres⟩`, hres passed whole to [S16]; in [S18] h is passed
  whole to `blankResidualOccurrence_lower_bound_nine`, destructured as `⟨h1, _⟩` (the parity of r only) and
  passed whole to `absurd` at r = 9. No projection (`.1`, `.2`, `.2.1`, `.2.2`) occurs in the modules.

Scratch (never evidence), stages ≤ 9: own_eval.lean (`#eval` E1–E17) evaluates only `itinerary` and Q of
`tiling` at `blankStage7` and at the agent's stage-8 and stage-9 fields (values, period cells, counts); a
counting-rule stand-in for one lap applied to `blankStage7` and the stage-8 field ONLY; V₇–V₉ formulas;
`blankCore`, `blankRing`, `blankCoreTrace` (a reviewed lower-stage trace, for comparison), lists of the
loop cells, the stage-8 period and the sides; `tiling`, `rotorOf`, `parity`, `cross`, `Tile.mate` on
explicit cells. Bounds: first returns in 1..1000, 5 indices per period, Q-orbits of 4 or 5 entries, the box
[−8, 7]² (256 cells). The agent's 19 other scratch Lean files (drafts, probes, form check, conformance and
negative-control files) have no `#eval`/`#reduce` and, outside comments, no stage index ≥ 10 (scanned).
Not vouched for by that scan: the generated `#check` listing of every declaration (dry run, from a copy of
`TurmiteLean/Parity`) and the scope-control text copies (NC1, NC2, NC6 carry a later stage or a lap of the
stage-9 field in TEXT only; never compiled).

The session's reading of the agent's scratch. By its listing of the names in own_eval.lean, that file also
uses `increment` (inside the stand-in), `axisEdge` (the start of each traversal), the projections `cell` and
`side` of a half-edge and the constructor `Rotor.right`, and its Q is `(tiling σ).curveGraph.Q`; no other
declaration of the repository is named in its code, types and the constructors of `Side` apart. The session's
own scan of the agent's 24 scratch Lean files outside its three copies of repository trees (the agent's 20,
and four copies of the two placed modules made for the inclusion check) agrees with the agent's: `#eval` in
own_eval.lean only and, outside comments, no stage index ≥ 10 after `lapIter`, `visitedIter` or
`BlankResidualOccurrence` and no lap or visited-set update of a stage-9 field. The 18 scope-control copies end
in `.lean.txt`: those of NC1 and NC6 carry the index 10 and those of NC2 a lap of the stage-9 field, as text.

The orchestrating session's scratch (never evidence), all at stages ≤ 9:
- Three `#eval` probes (18:57:20–18:58:01; 20 commands), on `blankStage7` and its own stage-8 and stage-9
  fields: its iterative trace (Q as `cross` of `(tiling σ).internal`) from `axisEdge`, compared with
  `itinerary` at the indices 0..8 for each of the three fields; the positive return indices of the axis edge
  within 0..8 (`blankStage7`), 0..4000 (stage 8) and 0..400 (stage 9); the first five entries of the stage-8
  itinerary compared with `blankCoreTrace` (different); its counting-rule stand-in (with `increment`) applied
  to `blankStage7` and to its stage-8 field ONLY, the nonzero values listed and the results compared with its
  stage-8 and stage-9 fields; the stage-9 occurrence counts among the first four cells, the stage-9 odd cells
  and those of them with count 0 (none); `rotorOf` of the stage-9 field compared with that of the stage-8
  field; the two itineraries at the indices 0..4 compared; the membership of its four loop cells in
  `blankCore` and `blankRing`. Listings and comparisons on the box [−10, 9]² (400 cells).
- Its shape probe (19:03): scratch proofs of all eighteen statements on scratch copies of [D1]–[D4] in a
  scratch namespace, of the shape the modules now have (`decide` on closed terms, `show`, `rw`); exit 0, no
  output. A copy with two deliberately false lines (the stage-9 trace against `blankCoreTrace`; `1 = 2`)
  failed at exactly those two lines.
- Otherwise type checks only: its statements probe (19:01) and, in its review, its conformance file, 23
  mutated statements, a type probe of the two auxiliaries and the diagnostics reruns of the next item. They
  name the stage indices 5, 7, 8 and 9, the fields `blankStage6`–`blankStage9` and the traces `blankCoreTrace`
  and `blankEastTrace`; two mutants state the bounds r ≤ 11 and 11 < r.
- A type check that fails is still an elaboration: to reject a control, the elaborator reduces terms of the
  two statements it compares. The session therefore reran all 39 Lean-level controls (its 23 and the agent's
  N1–N16), each alone, with elaborator diagnostics (21:05–21:06; every counter listed), and a scratch copy of
  the six theorems of Stage9ResidualTarget.lean (20:57). Each control has exactly one error: 38 type
  mismatches and one elaboration timeout (the session's control `visitedIter 8` for `visitedIter 9` in [S12]:
  a rejection by exhaustion, not a refutation). `StageAnchorFree` is unfolded by three controls only, the
  index shifts of the target (`BlankResidualOccurrence 9` against 7: the agent's N2 and the session's copy of
  it; against 5: the session's). None of the three lists an unfolding or a comparison of `GammaCell`,
  `CompanionCell`, `visitedIter` or `lapVisited`: the comparison ended at the premise of `StageAnchorFree`,
  before its four conjuncts, the two lookahead conjuncts among them. `CompanionCell` is listed for none of the
  39; `GammaCell` only for the two controls of [S15], at stage 9. What the runs do list, for seven controls,
  is reduction of stage fields at a variable cell, through `visitCount` and `gammaIndicator`: of `lapIter k
  blank` with k ≤ 9 (five controls; 12 to 16 seconds for the index shift to 7), of `lapSymbols` of the
  explicit stage-6 and stage-7 fields (one) and, for the timeout, of the fields and visited sets inside
  `visitedIter 9 blank` and `visitedIter 8 blank` (`lapVisited`, laps ≤ 8). The six proofs list no unfolding
  of `StageAnchorFree`, `CompanionCell`, `lapSymbols`, `lapIter`, `visitedIter` or `visitCount`, by the
  elaborator or by the kernel; they unfold `GammaCell` at stage 9, `AllOddCornerFreeResidual` and
  `BlankResidualOccurrence`. The agent's generator says of its controls "nothing is evaluated"
  (make_conformance.py; the same words stand in the previous milestone's committed copy): inexact in this
  sense, and left as run.

No new module, probe or scratch file of either party evaluates anything beyond stage 9: for the agent by
the session's audit of every tool input of its transcript (Phases 0 and A), its reading of own_eval.lean
and the two scans above; for the session by its own log, a scan of its 54 scratch Lean files (15, and 39
single-control copies) and the diagnostics above. The prescribed verifier run (V1), the root `verify.sh`
replica and the agent's dry run of the statement listing and kernel audit re-check or list every existing
module; what the existing modules evaluate was not inspected for this statement. The session has not
considered what lap 9 gives.

## §G What is not claimed, and the precise remaining question

"Failure at stage 9 does not exclude all later returns." "These proofs may use full authentic stage
fields. They do not establish recovery from M6’s permitted data alone." "Even a positive occurrence
establishes neither an actual collision nor failure of determination on R." NOT CLAIMED: anything about
stage 10, Γ₁₀, the lap-10 companions or a return r ≥ 11; evaluation beyond stage 10 or a search at another
return, empirical runs, certified twins or their reachability, collision or determination proofs,
extraction, transducer changes or Addendum 4. The precise remaining question: whether
`BlankResidualOccurrence r p` holds for some odd return r ≥ 11 and some half-edge p; returns 1, 3, 5, 7, 9
are excluded ([S18]), which bounds where an occurrence could be and is no evidence that one exists.

## Verification

V1: 225 `Compiled` lines; 0 warning/error lines; "Proof-source scan passed for 227 Lean files"; signatures
6,393 → 6,415; kernel records 11,127 → 11,151: the 22 declarations, `blankStage8._proof_1` (type
`LawfulBEq (Int × Int)`; propext, Quot.sound) and `blankStage8._proof_2` (`NeZero (3 + 1)`; propext), named
after [D3] `blankStage8` (BlankStage89.lean:49); no matcher, equation, simp or `decide` auxiliary,
no new record of an
existing name; "Preserved all 548 baseline named signatures and 1198 kernel dependency records." Footprints
of the 22: all three standard foundations 14, propext + Quot.sound 6, none 2 ([D1], [D2]). Baseline counts
from docs/m6_stage7_residual_components_evidence. Inclusion: all checks pass; failure test exits 1.
Conformance: 18 statements + 4 definitions, exit 0, no diagnostic; Lean-level negative controls N1–N16:
one Type mismatch each at its own line, each inside the boundary (rule (f) of the scope scan checked the
file's TEXT before it was compiled). Scope scan PASS; NC1–NC6 exit 1 each (out-of-bound terms as text only).
Archives: 91 directories / 4,481 tracked files byte-identical before (19:56:14) and after (20:09:40),
against the agent's before-list and the orchestrating session's list; 68 of them (797 files) protected by
the edited verifier. Untracked 1,514 OK; tracked: exactly `All.lean`, `verify_parity.sh`,
`TheoremStatements.lean` differ. Refusal rehearsal: 81 ok, 0 failed. Root `scripts/verify.sh` on a fresh
replica: exit 0; output identical to the preserved original docs/m6_stage7_residual_components_evidence/
existing_verify_sh_output.txt; its 3 regenerated files identical to the tracked copies.

Reproduced by the orchestrating session before placement (from 20:49), with its own tools:
- its conformance file, generated from the fixed statements (18 statements given the bare names, 4 definitions
  by `rfl`): exit 0, no diagnostic; the kernel footprint of the 22 names as above;
- 23 mutated statements: each fails at its own line, 22 with a type mismatch and one with an elaboration
  timeout; all 39 controls of both parties rerun with diagnostics (§F);
- its type probe of the two auxiliaries: the types and footprints above;
- its independent inclusion check: 6,393 signatures and 11,127 records unchanged; 22 + 2 added;
- each new module compiled alone: exit 0, no output; `lake build --no-build`: up to date (248 jobs);
- the state (20:52): HEAD the baseline, nothing staged, the 4,481 archive files and the 1,514 untracked files
  identical, 5,073 of the 5,076 tracked files identical, the record intact, the four verifier edits as fixed;
- both modules read line by line against the fixed statements; the citations, the printed statements, the
  declaration index and the two import closures of this report checked by script (53 and 61 modules besides
  the module itself, Std included; no Replay module in either);
- the output of the root `verify.sh` replica against the preserved original, and the evidence copies of the
  blind classification, its evaluation file and its output against the hashed scratch files: identical
  (`cmp`).

It did NOT rerun the verifier, the refusal rehearsal or the root `verify.sh` replica: it read their
evidence. It read in full the agent's two logs, its blind classification and evaluation file, its
reconciliation note, the evaluation-site listing, the negative-control file, the form check and the
`verify.sh` comparison; the two generated listings, the scripts and the other outputs it checked by script
or in part.

Failed or rerun commands (the agent's):
- Phase 0: F1, 19:16:12 — one of the six words in a file name in a clock entry; corrected in place.
- Phase A: F2, 19:48:39 — a name listing too broad (output too large); fixed and rerun. F3, 20:11:21 — the
  inclusion failure test's setup stopped at its own assertion; fixed and rerun. F4, 20:26:54 — a scratch
  scan's file list missed one file; fixed and rerun.
Log notes N0–N3 and the tool refusal R1 (the cleanup removal of two scratch replicas; not retried) are in
failures_and_reruns.txt with every entry; compile_rounds.txt holds the compile rounds.

The session's own failed, denied or corrected commands, as far as its log and notes record them. Before
the record: none. In preparation: the first run of its check of the brief exited 1 on two false hits of its
leak-word list (a word inside "at least"; a number word in the author's own sentence), the list was narrowed
and the check rerun (0 problems); the same check warned of unbalanced quote marks where the sealed note
wraps a quotation, and those quotations were re-checked on the joined text (all found in the commission);
its first probe printed a needlessly long list. In the review: the report-rule walk of its audit tool
(Incidents) was patched; its loop over the 39 single-control files printed a wrong exit status for each (a
command substitution in the same string reset it), and the errors were counted from the outputs instead; its
first parser of the diagnostics of the six theorems printed nothing, and that output was read directly; its
report checker did not find the declaration index in the form returned (the index is now in the checker's
form); its first build of the commit message left uneven blank lines between items and was rebuilt (the
other lines identical). After the agent's third stop: its first corrected draft of this report failed the
agent's citation check on two bare references in its own new sentences; they were reworded and the check
rerun. None of these wrote into the repository.

## Edits to existing files

`TurmiteLean/Parity/All.lean`: two imports appended (222 → 224). `scripts/verify_parity.sh`: the four
fixed edits (numstat 6/4, 162 → 164): header milestone list, header archive list, historical list
(+ `docs/m6_stage7_residual_components_evidence`, 68 entries), compile loop (+ the two modules, 225).
`scripts/parity/TheoremStatements.lean`: regenerated (+22). New: `BlankStage89.lean` (180 lines; closure 53),
`Stage9ResidualTarget.lean` (93 lines; closure 61), the evidence directory (37 files at the end of Phase A;
Phase B adds `citation_check.py` and its output and replaces `failures_and_reruns.txt`).
The record and this report were placed by the orchestrating session. No earlier report was edited.

## Incidents

The orchestrating session:
- Paste 18:52:11, branch 18:53:50, record placed 18:56:07. What preceded the record is disclosed in its
  header: every command of the session up to the record (none displayed a Lean source; the baseline hashing
  read every tracked file and displayed none; the header names the two documents of the repository that were
  opened), and that the harness re-displayed the two committed stage-7 modules to the session together with
  the commission.
- Before the record, in thought only (disclosed in the header): it planned the round, remarked that stage 9
  might take more work than stage 7 because the earlier pattern need not persist, recalled the stage-7 field
  as the committed module states it, began the phrase "lap 7 from this: rotors" and stopped. It determined no
  rotor, itinerary, visit count or symbol of stage 8 or of a later stage and had no expectation about the
  verdict.
- After the record it ran the bounded probes of §F (from 18:57:20) and fixed the statements from their outputs
  (statements probe 19:01, shape probe 19:03). It has not considered what lap 9 gives.
- Between 18:58:01 and 19:01:11 a name-clash check of the session's (`grep -l -w` over a list of files that
  contained the pattern `TurmiteLean/Parity/Blank*.lean`) read the `BlankReplay` modules, which its briefs
  keep closed. With `-l` it prints file names only; it printed no name of those modules and no content of any
  file.
- At 20:49, in the review, the report-rule comparison of its transcript-audit tool opened every file under the
  agent's scratch directory (12,058 files) to count lines identical to report lines; 66 of them carry `Replay`
  in their names (18 copies of the six closed modules and 48 copies of their build products, inside the
  agent's three copies of repository trees). The tool printed each file's name and line count and no content;
  it now skips those three directories.
- Its brief withheld its derivation, the expected verdict, the module names and the statements. The agent's
  classification was hashed (19:29:26) before the sealed directory was named (19:35:33). The session compared
  the two derivations before unsealing; they agree on every item (one difference of form: the agent wrote the
  two fields with a disjunction, the fixed definitions use nested `if`s; the agent's form check closes it at
  every cell). The agent was not uninformed: the open brief had given it the commission with its §5, the
  record's header, the reviewed modules of the earlier stages and the previous milestone's report, blind
  classification and tools; and, as the agent disclosed, the harness displayed to it at launch the session's
  project notes and the index of its memory notes, which state the stage-7 verdict and no fact about stage 8
  or 9. The session's detailed notes, to which it added its stage-8 and stage-9 findings after the launch,
  were not opened by the agent: no tool input of its transcript names that directory.
- Six statements of the session's were inexact. The agent found them on its Phase B re-readings and stopped
  twice for them, each time before staging anything. First stop, four statements. In this report: the list of
  names in the agent's blind file lacked `curveGraph` and its `Q` while saying that no other declaration
  occurs there. In this report and in the commit message: the sentence on what read the dry copy had Lean read
  the module copies, whereas Lean read the listing generated there. In the commit message: the agent's own
  scan was given the session's coverage (24 files; it covered 20); and the outputs of the agent's dry run were
  said not to have been inspected, whereas it had compared both by script with the prior evidence. Second
  stop, two statements in this report, both in the wording of that correction: the sentence on the agent's
  clash check left out, as it had from the first, the paths to which the check's file listing was restricted,
  so that it could be read as covering every tracked Lean source; and this item had assigned the sentence on
  the dry copy to the report alone. All six are corrected.
- A citation without its name. At its third stop, again before staging anything, the agent's citation check,
  run on the placed report at 21:39:02, failed on one reference in a sentence of the agent's own returned
  text: the reference to line 49 of BlankStage89.lean stood without the declaration's name before it. The
  session's report checker had counted that reference (1 of 30 without a name) and not treated it as a
  problem, and the session had not run the agent's check on the composed report before any of its go-aheads.
  The name is now inserted, at the agent's proposal. The session then ran the agent's check itself: its first
  corrected draft failed it on two bare references in the session's own new sentences, which were reworded;
  the text placed now passes it.
- It edited the returned report text before placing it, replaced its own placement once before the first
  go-ahead (one sentence of this item and one list of names in §F), and corrected the placed file three times,
  once after each of the agent's stops. After the first: the two passages of this report named above (beside
  the second, the sentences on reading tools and on the clash check were reworded), the item above and this
  one, and the end of the audit paragraph. After the second: the clash-check sentence, the item above and this
  one, one clause on the session's own commands under Verification, and the end of the audit paragraph. After
  the third: the citation, one more clause on the session's own commands under Verification, the item above
  and this one, and the end of the audit paragraph. Changed, against the returned text: the declaration index
  of §D, re-set as a paragraph of its own in the form the session's checker reads, with an introductory clause
  (the same 22 entries); the body of §E, whose two boundary sentences about the agent's files are replaced by
  one sentence for both parties that points to §F; in §F, the two closing sentences of the returned scratch
  paragraph, replaced by the closing paragraph for both parties; under Verification, in the agent's sentence
  on the two auxiliary records, the name `blankStage8` inserted before the reference to line 49 of
  BlankStage89.lean, that line now being two lines. Added: in §F the session's reading and scan of the agent's
  scratch files, the session's own scratch and the diagnostics reruns; under Verification the session's
  reproduction and its own failed commands; two sentences under Edits; this section and the Attribution. Blank
  lines were added before the index, before the scratch paragraph of §F and before the agent's list of failed
  commands. Everything else is line for line as returned, except that the unchanged closing sentences of §E
  are re-wrapped. The placed file is longer than the budget the session had set the agent (200 lines): the
  additions are the session's.

The agent:
- B1, 19:18:00 (Phase 0): one message carried two tool calls (two Reads, of the reviewed modules
  BlankStage45.lean and Stage5ResidualTarget.lean), against the brief's rule of one call per message. B2,
  19:26:51–19:26:56 (Phase 0): one message carried a Write (its file of compile rounds) and a shell call (a
  clock entry). The agent noticed neither; the session's transcript audit found both and named them in the
  continuation message, and the agent logged them on receipt (19:35:23). No message of Phase A carries more
  than one call.
- R1, 20:23:11 (Phase A): its cleanup command, a loop removing its two scratch replicas with the target
  written as a shell-variable expansion (the brief had asked for an absolute path), was refused by the
  harness's safety check. The agent did not retry it in any form (the session read every later call); the
  clock entries carried by the same command were lost with it and re-logged at 20:23:41. The two replicas (290
  MB and 431 MB by the session's measurement) are still in its scratch directory.
- Form: its scratch directory holds three copies of repository trees: the dry-run copy of `TurmiteLean/Parity`
  (225 Lean files; the brief prescribes a copy, not a link) and the two replicas, and so copies of the closed
  Replay modules. No tool input of the agent opens a copy of a closed module with a reading tool or a content
  search. The statement generator read the module files of the dry copy, and Lean the listing generated there
  (importing the repository's own build); the root verifier ran in its replica; each as it does in the
  repository. Its clash check read 301 tracked Lean sources: those that `git ls-files` lists under
  `TurmiteLean.lean`, `TurmiteLean/` and `scripts/`, except the six Replay modules and the two generated
  listings. Its citation check lists file names and opens cited files only.
- Form: its report text has 221 lines against the brief's budget of 200 (it could not count by script and
  estimated about 196). Beyond the brief it added two evidence files (form_check.lean.txt and its status). Its
  hand-back was composed across a harness interruption (an output limit, 20:43:41) and issued at 20:48:52.
- F1–F4 and the notes N0–N3 above.

Phase B (the agent's re-reading of this file and of the commit message, its citation check, the staging
and the commit) is recorded in the commit message and in failures_and_reruns.txt.

The session's transcript audit of Phases 0 and A (two passes over every tool input, 281 calls: 80 Reads,
173 shell commands, 24 Writes, 2 Edits, 2 hand-backs): two messages with two calls each (B1, B2); every one
of the 173 shell commands begins with the `cd` into the repository; every git invocation is `git -C` and
read-only; 51 Python invocations, all `python3 -I`; 39 placements into the repository by `cp`, each alone in
its command (the two modules, `All.lean`, `verify_parity.sh` and 35 copies of evidence files), and no other
write there except build products under `.lake` and the verifier's own files; no staging and no commit; no
protected tree named, no path under the session's notes, and of the session's scratch, besides the agent's
own scratch directory, only the session's inputs, its baseline lists and the previous agent's scratch
directory (its tools, logs, templates, blind classification and evaluation file were read); the sealed
directory first named (19:35:33) after the continuation
message (19:34:56 in its transcript); no reading tool applied to a closed module; `lake` and `lean` run with
the repository in effect, or inside the replica subshell for the root `verify.sh`; one result flagged as an
error (R1). Of Phase B, the 25 calls up to the agent's third stop were listed and read: one per message,
no write into the repository. The rest of Phase B is audited after the commit and cannot be reported here.

## Attribution

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the
orchestrating Claude Fable 5.2 session. The subagent returned the text in its hand-back; the orchestrating
session edited it as stated under Incidents and placed the file.
