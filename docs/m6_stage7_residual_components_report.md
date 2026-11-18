# The all-odd, corner-free residual target at stage 7 of the blank history (m6-stage7-residual-components)

**Status.** Verdict **B. No occurrence at stage 7.** No half-edge p satisfies
`BlankResidualOccurrence 7 p` ([S17]). A simple complete exclusion carries it, as the commission's §5
asks: every stage-7 odd cell lies on Γ₇ ([S15]). For EVERY p, clause (d) at p's own cell makes that cell
odd and the second conjunct of `StageAnchorFree` at p's own cell puts it off Γ₇ (the reviewed
`allOddCornerFreeResidual_own_cell` (Stage5ResidualTarget.lean:68)); the two cannot both hold ([S16]).
The candidate population is empty: no component is classified, and stage 8 was not constructed. Not
checked—not needed for exclusion: the two conjuncts of `StageAnchorFree` about the field after lap 7.
With the reviewed lower bound 7 ≤ r, any occurrence has 9 ≤ r ([S18]): a lower bound, not evidence that
one exists. Every fixed statement of the orchestrating session ([D1]–[D2], [S1]–[S18], inserted by script
into two new modules) closed exactly as stated; no helper lemma was added. PROVED (kernel-checked) means
verified by the single verifier run V1 (13:55:18–13:58:05, exit 0, `verify_parity: PASS`). All times are
GMT on 2026-11-18.

## §A The target

From `AllOddCornerFreeResidual` (Stage3ResidualTarget.lean:33) and `BlankResidualOccurrence`
(Stage3ResidualTarget.lean:41), verbatim, with σ₇ = `lapIter` (Transport.lean:57) 7 `blank`
(Returns.lean:44) and V₇ = `visitedIter` (Transport.lean:61) 7 blank `emptyVisited` (Returns.lean:51):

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

The five conjuncts of `AllOddCornerFreeResidual` are called (a)–(e) below, in this order, and K(p) is the
set of half-edges curve-connected to p in the tiling of σ₇. `StageAnchorFree` (ComponentToggle.lean:346)
asks of every cell w of K(p): (1) `V₇ w = true` and (2) `¬ GammaCell σ₇ w`, off Γ₇ through either arc
(`GammaCell` (Companions.lean:38)): stage-7 conjuncts; (3) `¬ GammaCell (lapSymbols σ₇) w`, off Γ₈, and
(4) `¬ CompanionCell (lapSymbols σ₇) w`, off the companions attached by lap 8 (`CompanionCell`
(Companions.lean:41)): they refer to stage 8.

## §B The authentic stage-6 and stage-7 data

Lap 5 (reviewed): σ₅ is `blankStage5` (BlankStage45.lean:39) by `lapIter_five_blank`
(BlankStage45.lean:130); its complete first directed period has length 20 (`exists_lap_blankStage5`
(BlankStage45.lean:56)); its visit counts are 2 on `blankCore` (BlankEarlyStages.lean:37), 1 on
`blankRing` (BlankEarlyStages.lean:40), 0 elsewhere (`visitCount_blankStage5` (BlankStage45.lean:74)).

Stage 6: [S1] gives `lapSymbols` (Lap.lean:84) of σ₅ = [D1] (2 + 2 = 0 on the core, 1 + 1 = 2 on the ring,
0 + 0 elsewhere; closed `Fin 4` arithmetic) and [S2] `lapIter 6 blank` = [D1], through `lapIter_succ'`
(Returns.lean:112).

Lap 6: the frozen `itinerary` (Itinerary.lean:30) of [D1] at indices 0–4 is `blankCoreTrace`
(BlankEarlyStages.lean:54) followed by the axis edge ([S3]); closure, the first-return property over 1..3
(minimality) and `exists_lap_of_first_return` (LapTrace.lean:37) give the complete first directed period,
of length 4 ([S4]); [S5] gives the visit count of every cell, through
`visitCount_eq_count_of_first_return` (LapTrace.lean:42).

Stage 7: [S6] gives `lapSymbols` of [D1] = [D2] (0 + 1 = 1 on the core, 2 + 0 = 2 on the ring, 0 + 0
elsewhere) and [S7] `lapIter 7 blank` = [D2]. The FROZEN stage-7 itinerary at indices 0–4 is again
`blankCoreTrace` closed at the axis edge ([S8]): the complete first directed period has length 4 ([S9]),
the visit counts are [S10]; no stage-7 symbol is updated.

Visited sets: derived through the reviewed update `visitedIter_succ'` (Returns.lean:117) and `lapVisited`
(Lap.lean:88) from V₅ = core ∪ ring (`visitedIter_five_blank` (BlankStage45.lean:151)) and the visit
counts of laps 5 and 6, not from the symbol support: V₆ = V₇ = core ∪ ring ([S11], [S12]).

| stage | field (0 at every other cell) | frozen period | visit counts (0 elsewhere) | visited set |
|---|---|---|---|---|
| 5 (reviewed, cited above) | 2 core, 1 ring | 20 | 2 core, 1 ring | core ∪ ring |
| 6 | [D1]: 2 ring; [S1], [S2] | 4 ([S3], [S4]) | 1 core ([S5]) | core ∪ ring ([S11]) |
| 7 | [D2]: 1 core, 2 ring; [S6], [S7] | 4 ([S8], [S9]) | 1 core ([S10]) | core ∪ ring ([S12]) |

## §C The stage-7 checks

Frozen stage-7 geometry ([S8]–[S10]): the directed period of Γ₇ is the four-entry core loop. [S13]: the
stage-7 odd cells are exactly the four cells of `blankCore` (symbol 1; the ring carries 2, every other
cell 0). [S14]: the cells of Γ₇, through either arc, are exactly the core cells (`gammaCell_iff`
(Companions.lean:43) and [S10]): `GammaCell` asks for SOME side on the origin component, so a cell passed
once is a cell of Γ₇; nothing is claimed about the component of a core cell's other arc.

The simple complete exclusion is [S15]: every stage-7 odd cell is a cell of Γ₇. It covers every half-edge,
as p's own cell belongs to K(p) (reflexivity): by the reviewed `allOddCornerFreeResidual_own_cell` the
target needs that cell odd and off Γ₇; [S16] is the resulting, cellwise exclusion (component inequality is
not used). It replaces the population analysis: the components incident to a stage-7 odd cell off Γ₇ form
an empty set, by [S15], so no component was classified and candidate completeness does not arise.

Conditions of the target at p (on the cells and half-edges of K(p)):

| condition | at stage 7 |
|---|---|
| (a) 1: every cell visited (V₇) | not checked—not needed for exclusion (V₇ itself: [S12]) |
| (a) 2: no cell a cell of Γ₇ | USED at p's own cell; with (d) there it contradicts [S15] |
| (a) 3, 4: off Γ₈, off the lap-8 companions | not checked—not needed for exclusion; stage 8 not constructed |
| (b) mirror-line avoidance, `MeetsLine` (AxisIncidence.lean:48) | not checked—not needed for exclusion |
| (c) the upper half-plane, `AboveLine` (AxisEdges.lean:219) | not checked—not needed for exclusion |
| (d) every cell odd | USED at p's own cell |
| (e) no corner cell, `IsCornerCell` (CornerCells.lean:28) | not checked—not needed for exclusion |

No condition marked as not checked is presented as true or false. Counter-witness, the same for every
half-edge p: p's own cell. The target needs it odd ((d)) and not a cell of Γ₇ ((a) 2); by [S13] and [S14]
a cell is odd at stage 7 exactly when it is a core cell, that is exactly when it is a cell of Γ₇. The
kernel-checked failure statement is [S16].

Remark, not a theorem and not used by the verdict: V₇ (core ∪ ring, [S12]) is larger than the set of Γ₇
cells (the core, [S14]), so at stage 7 the first two conjuncts of `StageAnchorFree` alone do not clash at
every p's own cell, and the parity clause (d) is what excludes.

## §D The verdict

Printed by the conformance run; no hypothesis beyond the repository's definitions and [D1]–[D2]:

```
[S13] stage7_odd_iff : ∀ (x : Cell), parity (lapIter 7 blank x) = 1 ↔ x ∈ blankCore
[S14] gammaCell_stage7_iff : ∀ (x : Cell), GammaCell (lapIter 7 blank) x ↔ x ∈ blankCore
[S15] no_odd_cell_off_origin_curve_stage7 : ∀ (w : Cell), parity (lapIter 7 blank w) = 1 → GammaCell (lapIter
    7 blank) w
[S16] stage7_no_allOddCornerFreeResidual : ∀ (p : LatticeHalfEdge), ¬AllOddCornerFreeResidual (lapIter 7
    blank) (visitedIter 7 blank emptyVisited) p
[S17] no_blankResidualOccurrence_seven : ∀ (p : LatticeHalfEdge), ¬BlankResidualOccurrence 7 p
[S18] blankResidualOccurrence_lower_bound_nine : ∀ (r : Nat) (p : LatticeHalfEdge), BlankResidualOccurrence r
    p → 9 ≤ r
```

[S2] and [S7] read `lapIter 6 blank = blankStage6` and `lapIter 7 blank = blankStage7`. [S16] applies the
reviewed `allOddCornerFreeResidual_own_cell` and [S15]; [S17] applies [S16]. [S18] combines [S17] with the
reviewed `blankResidualOccurrence_lower_bound` (Stage5ResidualTarget.lean:87), whose 7 ≤ r rests on the
reviewed exclusions at the returns 1, 3 and 5: r is odd, 7 ≤ r and r ≠ 7. It is a lower bound on where an
occurrence could be, not evidence that one exists; nothing beyond stage 7 was evaluated for it, and it
authorises no evaluation of stage 9.

The commission states the negative target; it is [S17]. The other statements were fixed by the
orchestrating session: [S1]–[S12] for the authentic data of §4, [S13]–[S16] for the simple exclusion of
§5, and [S18] for the symbolic lower bound that §7 allows.

Index of the new declarations (label, name, line; checked by the session's script, 20 of 20):
BlankStage67.lean — [D1] blankStage6 36, [D2] blankStage7 39, [S1]
lapSymbols_blankStage5 43, [S2] lapIter_six_blank 62, [S3] itinerary_blankStage6_trace 66, [S4]
exists_lap_blankStage6 69, [S5] visitCount_blankStage6 73, [S6] lapSymbols_blankStage6 85, [S7]
lapIter_seven_blank 103, [S8] itinerary_blankStage7_trace 108, [S9] exists_lap_blankStage7 111, [S10]
visitCount_blankStage7 115, [S11] visitedIter_six_blank 128, [S12] visitedIter_seven_blank 148;
Stage7ResidualTarget.lean — [S13] stage7_odd_iff 32, [S14] gammaCell_stage7_iff 47, [S15]
no_odd_cell_off_origin_curve_stage7 57, [S16] stage7_no_allOddCornerFreeResidual 63, [S17]
no_blankResidualOccurrence_seven 69, [S18] blankResidualOccurrence_lower_bound_nine 76.

## §E Stage 8 and the lookahead clauses

Stage 8 was not needed and not constructed: no candidate survives the stage-7 checks, so the commission's
§6 did not apply. No new module, probe or scratch file of either party evaluates anything about stage 8
(§F says what that statement rests on, and that what the existing modules evaluate was not inspected).
The conjuncts `¬ GammaCell (lapSymbols σ₇) w` and `¬ CompanionCell (lapSymbols σ₇) w`: not checked—not
needed for exclusion. They occur only inside `StageAnchorFree`, as part of the target.

## §F The evaluation boundary used

In the modules, stages ≤ 7: the fields `blankStage5`, [D1] and [D2], the reviewed lists `blankCore` and
`blankRing`, and the reviewed trace `blankCoreTrace` (of stages 0, 1, 3 and 4), used for comparison only.
`lapSymbols` occurs only in BlankStage67.lean, applied to `blankStage5` and [D1] (through `congrArg`, to
`lapIter 5 blank` and `lapIter 6 blank`), never to [D2] or `lapIter 7 blank`; `lapIter` and `visitedIter`
occur with the indices 5, 6 and 7 only (in [S18], `lapIter r blank` occurs only inside the definition of
`BlankResidualOccurrence r p`, with r a variable); `lapIter_succ'` and `visitedIter_succ'` take 5 and 6
only. The stage-7 itinerary is evaluated FROZEN. From evaluation_sites.txt, site by site:
- Plain `decide` on closed terms, 32 occurrences: [S3], [S8] the whole trace (indices 0–4 against
  `blankCoreTrace ++ [axisEdge]`); [S4], [S9] three each (0 < 4, closure, first return); [S5], [S10] six
  each (the four premises of the counting lemma, the closed list counts and memberships); [S1], [S6] four
  each (core/ring disjointness, three `Fin 4` sums); [S13] three (`parity 1 = 1`, `¬ parity 2 = 1`,
  `¬ parity 0 = 1`); [S18] one (`∀ m : Nat, m < 9 → 7 ≤ m → m % 2 = 1 → m = 7`).
- Two further `decide` are not tactics: the Bool of `lapVisited`, written out in `show` in [S11] and [S12].
- `show` unfolds a goal definitionally in seven lines ([S1] and [S6] twice each, [S11], [S12], [S13]);
  `subst` substitutes r := 7 in [S18]. No `set_option` occurs, so no necessity probe was needed. No
  `unfold`, `simp`, `omega`, `rfl`, `decide +kernel`, `#eval` or `#reduce` occurs in the modules.
- Target-typed hypotheses (the unreduced future terms appear in these types only): in [S16] h is passed
  whole to the reviewed `allOddCornerFreeResidual_own_cell`, whose result (parity, ¬ GammaCell) is
  destructured; in [S17] h is destructured as `⟨_, hres⟩` and hres passed whole to [S16]; in [S18] h is
  passed whole to `blankResidualOccurrence_lower_bound`, destructured as `⟨h1, _⟩` (the parity of r only)
  and passed whole to `absurd` at r = 7. No projection (`.1`, `.2`, `.2.1`, `.2.2`) occurs in the modules.

Scratch evaluation (never evidence), all at stages ≤ 7:
- The agent's blind Phase-0 file own_eval.lean (`#eval` E1–E17) evaluates only: `itinerary` and the map Q
  of `tiling` at `blankStage5` (the reviewed stage-5 field) and at its own stage-6 and stage-7 fields, with
  the values of these three fields, the cell list of one period and the occurrence counts in it; its
  counting-rule stand-in for one lap, applied to `blankStage5` and to its stage-6 field ONLY, never to its
  stage-7 field; its visited-set formulas for V₅, V₆, V₇; the lists `blankCore`, `blankRing`,
  `blankCoreTrace` and `blankStage2Trace` (the last two reviewed traces of lower stages, used for
  comparison) and its list of the four sides; `tiling`, `rotorOf`, `parity`, `cross` and `Tile.mate` on
  explicit cells and sides. Bounds: first-return searches over the indices 1..1000; listings of one period
  and its closing index (21 indices for `blankStage5`, 5 for the other two fields); Q-orbits of 4 or 5
  entries; field and set comparisons on the box [-8, 7]² (256 cells). Not evaluated: `lapIter`,
  `visitedIter`, `visitCount`, `lapSymbols`, `lapVisited`, any walker term, any update by the stage-7
  traversal, any lookahead conjunct.
- The other scratch Lean files the agent wrote (drafts, tail probes, `#check @` file, auxiliary-record and
  kernel-footprint probes, conformance and negative-control files) contain no `#eval` or `#reduce` and,
  outside comments, name stages ≤ 7 only. The copies made for the scope-scan controls NC1 and NC2 (in its
  dry and its final run) carry, in text only, a stage index ≥ 8 and `lapSymbols` applied to the stage-7
  field; they were scanned as text and never compiled. Its dry run of step 9 compiled the prescribed
  generator's listing (`#check @` of every declaration of the repository) and ran the repository's kernel
  audit, as the verifier does; what those name was not inspected.
- The orchestrating session's probe (13:00:34–13:00:38; `#eval`), on `blankStage5` and its own stage-6 and
  stage-7 fields: the frozen itinerary of `blankStage5` at the indices 0..40 and of the other two fields
  at 0..8, with the return indices inside those bounds; the first 5 entries of the latter two compared
  with `blankCoreTrace`; its counting-rule stand-in applied to `blankStage5` and to its stage-6 field
  ONLY; the stage-7 occurrence counts among the first 4 cells, the stage-7 odd cells and those of them
  with count 0 (none); the stage-7 rotors compared with the stage-6 rotors. Comparisons on the box
  [-4, 3]². Its shape probe (13:02), closed by `decide` on scratch copies of [D1] and [D2]: the two
  traces, the two laps from closure and first return, the two cell lists, the counts and memberships on
  `blankCoreTrace`, the core/ring disjointness, five sums, three parities and the arithmetic of [S18]; a
  copy with two deliberately false lines (one compares the stage-7 trace with `blankStage2Trace`) failed
  at exactly those lines.
- Otherwise the session compiled type checks only: its statements probe (13:02), and in its review its
  conformance file, 22 mutated statements and a type probe of the two auxiliaries. They name the stage
  indices 3–7, the fields `blankStage4`–`blankStage7` and the reviewed traces `blankCoreTrace` and
  `blankStage2Trace`; two mutants state the bounds 10 ≤ r and 11 ≤ r.

No new module, probe or scratch file of either party evaluates anything beyond stage 7: for the agent by
the session's audit of every tool input of its transcript (Phases 0 and A), for the session by its own
log and a scan of its eight scratch Lean files. The prescribed verifier run (V1) and the root `verify.sh`
replica re-check every existing module, as in every milestone, and the agent's dry run of step 9 repeated
the verifier's statement listing and kernel audit; what the existing modules evaluate was not inspected
for this statement. In thought the session stayed inside the boundary (see Incidents).

## §G What is not claimed, and the precise remaining question

"Failure at stage 7 does not exclude all later returns." "These proofs may use full authentic stage
fields. They do not establish recovery from M6’s permitted data alone." "Even a positive occurrence
establishes neither an actual collision nor failure of determination on R."

NOT CLAIMED: anything about stage 8, Γ₈, the companions attached by lap 8 or any return r ≥ 9; evaluation
beyond stage 8, a search at another return, empirical runs, certified twins or their reachability,
collision or determination proofs, extraction, transducer changes or Addendum 4.

The precise remaining question: whether `BlankResidualOccurrence r p` holds for some odd return r ≥ 9 of
the blank history and some half-edge p. Returns 1, 3, 5 and 7 are excluded ([S18]): that bounds where an
occurrence could be, and is no evidence that one exists.

## Verification

The verifier, ONE invocation V1 (13:55:18–13:58:05): exit 0; `verify_parity: PASS`; 0 warning or error
lines; 223 `Compiled` lines; "Proof-source scan passed for 225 Lean files"; signatures 6,373 → 6,393;
kernel records 11,105 → 11,127; "Preserved all 548 baseline named signatures and 1198 kernel dependency
records." The 22 new records are the 20 declarations and two abstracted proof terms of [D1],
`blankStage6._proof_1` (`LawfulBEq (Int × Int)`; propext, Quot.sound) and `blankStage6._proof_2`
(`NeZero (3 + 1)`; propext): the instance proofs behind the list membership and the `Fin 4` literals of
the fixed text (the kinds of the prior `blankStage4._proof_1`/`_2`). No auxiliary record is named after
[D2]; there is no matcher, equation, simp or `decide` auxiliary and no new record of an existing name.
Kernel footprint of the 20 names: all three standard foundations 14; propext + Quot.sound 6. Baseline
counts from docs/m6_stage5_residual_components_evidence.

Further checks (the agent's):
- Inclusion: all checks pass; the 6,373 prior signatures and 11,105 prior records unchanged; added = the
  20 (BlankStage67.lean: 2 definitions, 12 theorems; Stage7ResidualTarget.lean: 6 theorems); the failure
  test (one existing record line altered) exits 1.
- Conformance: 18 statements and 2 definitions, exit 0, no diagnostic; negative controls N1–N14: one Type
  mismatch each, at its own line; scope scan PASS, its controls NC1–NC5 exit 1 each, for the intended
  reason (the NC1/NC2 copies carry a later-stage term in TEXT; never compiled).
- Archives: 90 directories / 4,444 tracked files byte-identical before (13:47:12) and after (13:58:44),
  against the agent's before-list and the orchestrating session's list; 67 of them (760 files) protected
  by the edited verifier; seven untracked Finder `.DS_Store` files inside seven of them are in no list.
  Against the orchestrating session's lists: untracked 1,514 OK; tracked, exactly `All.lean`,
  `verify_parity.sh`, `TheoremStatements.lean` differ. Refusal rehearsal: 80 ok, 0 failed.
- Root `scripts/verify.sh` on a fresh replica: exit 0; output identical to the preserved original
  docs/m6_stage5_residual_components_evidence/existing_verify_sh_output.txt, its 3 regenerated files to
  the tracked copies. The verifier's audit, statements and `TheoremStatements.lean` equal the dry run's.

Reproduced by the orchestrating session before placement (from 14:27), with its own tools:
- its conformance file, generated from the fixed statements (18 statements given the bare names, 2
  definitions by `rfl`): exit 0, no diagnostic; the kernel footprint of the 20 names as above;
- 22 mutated statements: each fails with one type mismatch at its own line;
- its type probe of the two auxiliaries: the types and footprints above;
- its independent inclusion check: 6,373 signatures and 11,105 records unchanged; 20 + 2 added;
- each new module compiled alone: exit 0, no output; `lake build --no-build`: up to date (246 jobs);
- the state: HEAD the baseline, nothing staged, the 4,444 archive files and the 1,514 untracked files
  identical, 5,032 of the 5,035 tracked files identical, the record intact, the three edits as fixed;
- both modules read line by line against the fixed statements; the citations, the printed statements,
  the declaration index and the two import closures of this report checked by script.
It did NOT rerun the verifier, the refusal rehearsal or the root `verify.sh` replica: it read their
evidence. It read the evidence's logs and notes; the two generated listings, the scripts and the long
outputs it checked by script or in part.

Failed or rerun commands (the agent's):
- Phase 0: F1 — one of the six words, inside a file name, in a clock entry of the agent's (written by the
  command of 13:15:24, found by a word scan at 13:26:22). Corrected in place.
- Phase A: none; no command failed and none was rerun.
Log notes N1–N5 (the F1 scan's scope; a `sed -i` on the agent's own log; two clock entries reworded; a
script string assembled before its first run) are in failures_and_reruns.txt with every entry, also any
written later; compile_rounds.txt holds the compile rounds (none failed except the intended ones).

The session's own failed, denied or corrected commands, as far as its log and notes record them. Before
the record: the search tool refused one pattern. In preparation: its tool-adapting script stopped at one
of its own assertions after writing nine files; its next command, a removal of those files, was DENIED by
the harness, and the session did not work around it (it changed the script to regenerate its own outputs,
corrected the count and reran it); the first draft of the brief carried one stale quotation of the
previous commission and was rebuilt before the launch. In the review: a comparison of footprint lines
first failed on a printed name (its conformance file opens `Classical`, so one foundation prints under
its short name; the 20 lines agree); a new report-check script first missed the label format of the fixed
statements; two audit scripts were first called with an argument missing. Each was corrected and rerun,
or replaced by another check. After the first go-ahead: a copy into its own archive directory was refused
for a read-only file there (the file was already identical). None of these wrote into the repository.

## Edits to existing files

`TurmiteLean/Parity/All.lean`: two imports appended (220 → 222). `scripts/verify_parity.sh`: the four
edits fixed by the orchestrating session (numstat 6/5, 161 → 162): header milestone list (two lines),
header archive list, historical list (+ `docs/m6_stage5_residual_components_evidence`, 67 entries),
compile loop (+ the two modules, 223). `scripts/parity/TheoremStatements.lean`: regenerated (+20). New:
`BlankStage67.lean` (162 lines; imports BlankStage45; closure 52 modules besides itself, Std included);
`Stage7ResidualTarget.lean` (88 lines; imports BlankStage67, Stage5ResidualTarget; closure 59); the
evidence directory, 35 files at the end of Phase A; Phase B adds `citation_check.py` and its output and
replaces `failures_and_reruns.txt` (and, if changed, `compile_rounds.txt`). The record and this report
were placed by the orchestrating session. No earlier report was edited.

## Incidents

The orchestrating session:
- Paste 12:55:37, branch 12:57:10, record placed 12:58:29, before any source, report or evidence file was
  opened for this milestone.
- Before the record, in thought only (disclosed in the record's header): it noticed that stage 6 is the
  stage of its thought-only step of the previous milestone, recalled that the stage-6 field is the stage-5
  field plus the increments of the stage-5 visit counts, wrote that relation down without evaluating it,
  and stopped. It had no expectation about the verdict.
- That earlier step (10:03:58, outside the previous commission's boundary; disclosed in the stage-5
  report) is not evidence. It was not used and not given to the agent; [S1] is proved from the reviewed
  `visitCount_blankStage5`.
- After the record it derived the result in thought, in the commission's order and inside its boundary
  (logged 13:00:14), and ran the bounded probes of §F: agreement. It has not considered what lap 7 gives.
- A slip of form: the command that verified the placed record also ran `chmod 644` on it, so a command
  that changes the repository was not alone in its command. The file's mode is rw-r--r--.
- Its brief withheld its derivation, the expected verdict, the module names and the statements. The agent's
  classification was hashed (13:27:20) before the sealed directory was named (13:31:17). The session
  compared the two derivations before unsealing; they agree on every item. The agent was not uninformed:
  the open brief had given it the commission with its §5, the record's header with the relation above,
  the reviewed modules of the earlier stages and the previous milestone's report, blind classification
  and tools.
- It edited the returned report text before placing it, and corrected the placed file after the agent's
  Phase B re-reading. Changed, against the returned text: the end of the Status (what PROVED means; the
  time convention, moved from Verification); a legend in §A; in §C the condition table and the
  counter-witness, in place of the returned sentence that they do not arise and of its prose list of the
  unchecked conditions; a note at the index of §D; the boundary sentences of §E and §F, extended to both
  parties, and in §F the root `verify.sh` replica and the agent's dry run beside V1; a completion of the
  description of own_eval.lean; the bullet on the agent's other scratch files, in the agent's corrected
  wording, to which the session added the words "outside comments". Added: the session's probes in §F,
  its review results and its own failed commands under Verification, one sentence under Edits, this
  section and the Attribution. Paragraph breaks and blank lines were added; §B and §G are otherwise word
  for word as returned. The commit message lists the changes. The placed file is longer than the budget
  the session had set the agent (200 lines; the returned text had 199): the additions are the session's.

The agent:
- B1, 13:19:42–13:19:45 (Phase 0): one message carried three tool calls (three Reads of the previous
  agent's tools), against the brief's rule of one call per message. It did not notice; the session's
  transcript audit found it.
- B2, 13:39:14 (Phase A): a `grep -rl` for the two new module names over `TurmiteLean/`, `scripts/` and
  `TurmiteLean.lean` read every file there, among them the Replay modules under `TurmiteLean/Parity/`
  that the brief keeps closed ("They are not needed, they are not evidence about stages 6–8, and some
  may describe stages beyond this commission's ceiling."). It printed no match, so no line of them was
  displayed. The agent noticed and logged it at once.
- B3, between 13:59:23 and 13:59:50 (Phase A): one message carried three tool calls, each a single `cp`
  into the evidence directory, alone in its command. The agent noticed and logged it at once.
- Form: for the dry run of the statement generator its scratch tree held a symbolic link to the
  repository's `TurmiteLean` (so that no closed module was copied); it removed the link as a link. The
  session's check of the tracked and untracked files found the repository as expected afterwards.
- F1 and the notes N1–N5 above.

Phase B (the agent's re-reading of this file and of the commit message, its citation check, the staging
and the commit) is recorded in the commit message and in failures_and_reruns.txt.

The session's transcript audit of Phases 0 and A (two passes over every tool input, 226 calls): two
messages with three calls each (B1, B3); every one of the 144 shell commands begins with the `cd` into the
repository; every git invocation is `git -C` and read-only; 44 Python invocations, all `python3 -I`; 36
placements into the repository by `cp`, each alone in its command, and no other write there except build
products under `.lake` and the verifier's own files; no staging and no commit; no protected tree named,
and of the session's scratch, besides the agent's own scratch directory, only the session's inputs, its
baseline lists and the previous agent's tools and logs; the sealed directory first named (13:31:17) after
the continuation message (13:30:41 in its transcript);
`lake` and `lean` run with the repository in effect, or inside the replica subshell for the root
`verify.sh`. Of Phase B, the calls up to the agent's last stop before the commit were listed and read: one
per message, no write into the repository. The rest of Phase B is audited after the commit and cannot be
reported here.

## Attribution

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the
orchestrating Claude Fable 5.2 session. The subagent returned the text in its hand-back; the orchestrating
session edited it as stated under Incidents and placed the file.
