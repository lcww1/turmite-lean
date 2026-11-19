# The residual-component target at stage 11 of the blank history (m6-stage11-residual-components)

**Status.** Verdict **B**: no half-edge p satisfies `BlankResidualOccurrence 11 p` ([S20], from [S19]).
All 30 fixed declarations (9 definitions, 21 theorems) closed exactly as stated; no helper was added.
Clause (d) of the target (every cell of the component odd) carries the verdict: sixteen odd stage-11 cells
lie off Γ₁₁, so the own-cell shortcut fails, and the component of each half-edge at those cells contains
a half-edge at an even cell ([S16]–[S18]). Highest newly constructed stage: 11; lap 11 not applied (§4).

## §1 Verdict and principal statements (printed from the conformance output, wrapped at 110 characters)

```
[S18] stage11_component_has_even_cell : ∀ (p : LatticeHalfEdge), parity (lapIter 11 blank p.cell) = 1 →
    ¬GammaCell (lapIter 11 blank) p.cell → ∃ w s, (tiling (lapIter 11 blank)).CurveConnected p { cell := w,
    side := s } ∧ parity (lapIter 11 blank w) = 0
[S19] stage11_no_allOddCornerFreeResidual : ∀ (p : LatticeHalfEdge), ¬AllOddCornerFreeResidual (lapIter 11
    blank) (visitedIter 11 blank emptyVisited) p
[S20] no_blankResidualOccurrence_eleven : ∀ (p : LatticeHalfEdge), ¬BlankResidualOccurrence 11 p
[S21] blankResidualOccurrence_lower_bound_thirteen : ∀ (r : Nat) (p : LatticeHalfEdge),
    BlankResidualOccurrence r p → 13 ≤ r
```

The hypotheses are exactly those printed; [S21] uses [S20], the oddness of r and the reviewed 11 ≤ r,
`blankResidualOccurrence_lower_bound_eleven` (Stage9ResidualTarget.lean:81). The commission states the
exclusion [S20] (outcome B) and describes the optional corollary [S21]; the orchestrating session fixed
[D1]–[D9] and [S1]–[S19]. BlankStage1011.lean — [D1] blankStage10 42, [D2] blankLap10Trace 46,
[D3] blankThree11 49, [D4] blankTwo11 52, [D5] blankOne11 55, [D6] blankStage11 59,
[D7] blankStage11Trace 63, [S1] lapSymbols_blankStage9 68, [S2] lapIter_ten_blank 90,
[S3] itinerary_blankStage10_trace 94, [S4] exists_lap_blankStage10 98, [S5] visitCount_blankStage10 103,
[S6] lapSymbols_blankStage10 111, [S7] lapIter_eleven_blank 138, [S8] itinerary_blankStage11_trace 142,
[S9] exists_lap_blankStage11 147, [S10] visitCount_blankStage11 153, [S11] visitedIter_ten_blank 160,
[S12] visitedIter_eleven_blank 178; Stage11ResidualTarget.lean — [D8] blankOff11 37, [D9] stage11Nearby 42,
[S13] stage11_odd_iff 45, [S14] gammaCell_stage11_iff 66, [S15] stage11_odd_off_iff 73,
[S16] stage11Nearby_connected 94, [S17] stage11Nearby_even 116, [S18] stage11_component_has_even_cell 131,
[S19] stage11_no_allOddCornerFreeResidual 140, [S20] no_blankResidualOccurrence_eleven 148,
[S21] blankResidualOccurrence_lower_bound_thirteen 156.

## §2 Authentic fields and complete-trace bridges

| stage k | field σₖ = `lapIter k blank` | frozen origin period | visit counts (every cell) | Vₖ |
|---|---|---|---|---|
| 9 (reviewed) | `blankStage9` (r1) | 4 (r2) | 1 on `blankEast`, else 0 (r3) | the block (r4) |
| 10 | `blankStage10` [D1]; [S1], [S2] | 44: [D2]; [S3], [S4] | 2: 10 cells, 1: 24 [S5] | the block [S11] |
| 11 | `blankStage11` [D6]; [S6], [S7] | 20: [D7]; [S8], [S9] | 2: 2 cells, 1: 16 [S10] | 34 cells [S12] |

Counts not listed are 0; the stage-11 period is inspected frozen. Reviewed: (r1) `blankStage9`
(BlankStage89.lean:53), `lapIter_nine_blank` (BlankStage89.lean:123); (r2) `exists_lap_blankStage9`
(BlankStage89.lean:131); (r3) `visitCount_blankStage9` (BlankStage89.lean:135), `blankEast`
(BlankStage89.lean:42); (r4) `visitedIter_nine_blank` (BlankStage89.lean:164); the block is [−2, 1]².
σ₁₀ is 0 on `blankEast` (3 + 1 = 0 in `Fin 4`), 2 on the other twelve block cells, 0 elsewhere; σ₁₁ is
3 on the four cells of `blankThree11`, 2 on `blankTwo11` = (0, −1), (0, 0), 1 on the twenty cells of
`blankOne11`, 0 elsewhere, also on the eight block cells passed twice by lap 10 (2 + 2 = 0), so the
support of σ₁₁ (26 cells) is not V₁₁ (a remark). Bridges: [S2], [S7] via `lapIter_succ'` (Returns.lean:112)
from [S1], [S6] (`lapSymbols` (Lap.lean:84) of the previous field, from the counts of its complete lap).
Origin traces: [S3], [S8] give the frozen `itinerary` (Itinerary.lean:30) at 0–44, 0–20, ending at the
axis edge; [S4], [S9] the complete first period by `exists_lap_of_first_return` (LapTrace.lean:37);
[S5], [S10] the visit count of every cell, on and off the trace, by `visitCount_eq_count_of_first_return`
(LapTrace.lean:42), the reviewed link to the curve-based `visitCount`; [S14] via `gammaCell_iff`
(Companions.lean:43). [S11], [S12] via `visitedIter_succ'` (Returns.lean:117) and `lapVisited`
(Lap.lean:88) from V₉, not from the support of the symbols.

## §3 The decisive condition

By `BlankResidualOccurrence` (Stage3ResidualTarget.lean:41) the target at stage 11 is: 11 is odd, and
`AllOddCornerFreeResidual` (Stage3ResidualTarget.lean:33) for σ₁₁, V₁₁, p, i.e. for p's component in the
frozen stage-11 tiling: (a) `StageAnchorFree` (ComponentToggle.lean:346), each cell w of it is visited
(a1), not a `GammaCell` (Companions.lean:38) of σ₁₁ (a2), and neither a `GammaCell` nor a `CompanionCell`
(Companions.lean:41) of `lapSymbols σ₁₁` (a3, a4: these concern stage 12). (b) It avoids the mirror line
(`MeetsLine` (AxisIncidence.lean:48)). (c) Its half-edges are `AboveLine` (AxisEdges.lean:219). (d) Its
cells are odd at stage 11. (e) None is an `IsCornerCell` (CornerCells.lean:28) of V₁₁. The reviewed
`allOddCornerFreeResidual_own_cell` (Stage5ResidualTarget.lean:68) forces p's own cell odd and off Γ₁₁;
by [S13]–[S15] the odd cells off Γ₁₁ are the sixteen of `blankOff11` (of the 24 odd cells, those of
`blankThree11` and `blankOne11`, eight lie on Γ₁₁), so the lemma alone does not decide the stage. Every
target representative has its own cell in `blankOff11`, so the 64 half-edges at those cells are a
complete presentation, each treated by itself (no duplicate or mirror-related representatives are
identified). Classes of p's own cell: 1 even; 2 odd on Γ₁₁ (eight cells); 3 odd off Γ₁₁. Classes 1, 2
fail at p's own cell by the lemma; for class 3, [D9] lists `cross p`, `cross (I p)`, `cross (I (cross p))`
with I the internal matching of the frozen stage-11 tiling; [S16] connects each to p (one, two or three
curve-graph steps), [S17] gives each of the 64 one at an even cell, [S18] combines them, so (d) fails.

| condition at stage 11 (clause) | excludes class: where (theorem) | not checked—not needed for exclusion |
|---|---|---|
| (a1) every component cell visited | — | classes 1, 2, 3 |
| (a2) no component cell on Γ₁₁ | 2: p's own cell (own-cell lemma) | classes 1, 3 |
| (a3) lookahead: no cell on the origin curve of `lapSymbols σ₁₁` | — | classes 1, 2, 3 |
| (a4) lookahead: no companion cell of `lapSymbols σ₁₁` | — | classes 1, 2, 3 |
| (b) the component avoids the mirror line | — | classes 1, 2, 3 |
| (c) every half-edge of the component above the line | — | classes 1, 2, 3 |
| (d) every component cell odd | 1: p's own cell (own-cell lemma); 3: an even cell ([S18]) | class 2 |
| (e) no component cell a corner of V₁₁ | — | classes 1, 2, 3 |

Witnesses (scratch nearby_eval.lean, not kernel-checked; [S17] is the checked content): first even entry at
position 0 for 34 of the 64, 1 for 22, 2 for 8: (−3, −3) sides N, E (even cell (−2, −2)), (−3, 2) E, S
((−2, 1)), (2, −3) N, W ((1, −2)), (2, 2) S, W ((1, 1)); every even cell met carries the symbol 0.

## §4 Highest newly constructed stage and the gate

Constructed: stages 10 and 11 (laps 9 and 10, [S1], [S2], [S6], [S7]) with V₁₀ and V₁₁. No candidate was
proved to satisfy all current-stage conditions (each fails clause (d), [S18], [S19]), so the gate was not
reached and lap 11 was not applied; the two lookahead conjuncts (a3, a4): not checked—not needed for
exclusion. No new module, probe or scratch file of the agent evaluates anything about stage 12. The
prescribed verifier run, the root `verify.sh` replica and the dry run of the statement listing and kernel
audit re-check or list every existing module; what the existing modules evaluate was not inspected for
this statement.

## §5 Scope audit (summary; details in the evidence file `scope_audit.md`)

New stages: 10 and 11. Frozen curves: the stage-10 origin curve (period 44, the lap applied), Γ₁₁ (period
20), the visit counts of every cell, and [D9]'s entries in the frozen stage-11 tiling; in scratch also the
itineraries of stages 9, 10 and 11 and Q-orbits in the frozen stage-11 tiling. Gate: not reached.
The established verifier re-checked the existing modules; what they evaluate was not inspected.

## §6 Verification and preservation (the agent's checks)

Numbers from my runs; baselines (left of →) read in PREV = `docs/m6_stage9_residual_components_evidence`.
Verifier, one invocation (2026-11-19 00:05:30–00:08:19 GMT): exit 0, `verify_parity: PASS`, no line with
`warning` or `error`; `Compiled` 225 → 227; source scan 229 files; signatures 6,415 → 6,445; kernel
records 11,151 → 11,183: the 30 declarations, `blankStage10._proof_1` (`LawfulBEq (Int × Int)`) and
`._proof_2` (`NeZero (3 + 1)`), no new record of an existing name; preserved 548 / 1198; footprints
⊆ {propext, Classical.choice, Quot.sound}. Archives 92 / 4,520 identical before and after; tracked
baseline: exactly `All.lean`, `TheoremStatements.lean`, `verify_parity.sh` differ; untracked 1,514
identical. Rehearsal: 82 ok, 0 failed. New modules recompiled alone: exit 0, no output. Inclusion check
PASS; conformance without warning or error. Rejected proofs K1–K20, each alone with diagnostics: 20 type
mismatches, 0 timeouts, 0 other errors; unfolded: `AllOddCornerFreeResidual` (K1), `BlankResidualOccurrence`
(K19) and others (scope_audit.md §9), no watched name (`StageAnchorFree` … `visitCount`). Companion file (no
output): 18 mutated statements refuted, K16's proved true, K9's not known. Text only, scope scan exit 1
each: NC1–NC7, among them a stage index 12 after `lapIter`, `lapSymbols blankStage11` and the shift to
`BlankResidualOccurrence 9`. Root `verify.sh` on a fresh replica (00:12:39–00:13:25): exit 0, output
identical to the preserved PREV/existing_verify_sh_output.txt, and the files it regenerated
(`scripts/TheoremStatements.lean`, `docs/kernel_*_audit.txt`, `docs/theorem_statements.txt`) identical
to the tracked copies. Failed or rerun commands of mine (all in `failures_and_reruns.txt`):
- F2, dry companions, 2026-11-18 23:59:12: two recursion-depth errors; fixed, rerun 2026-11-19 00:00:04.
- F3, dry control classification, 2026-11-19 00:01:14: diagnostics not parsed; fixed, rerun 00:02:55.
- N3, scratch-file scan, 00:15:04: rerun at 00:18:35 to cover a file written after it; first output kept.
- N5, `make_scope_audit.py`, 00:19:20: inexact sentences; edited, rerun 00:51:06; first output kept.
- N6, `make_scope_audit.py`, 00:51:06: nearby_eval.lean not name-listed; fixed, reruns 01:16:18, 01:17:10.
- C1, combined draft without the option, 2026-11-18 23:42:15: intended (the necessity test).
- Log text of mine corrected in place, no rerun: F1 (Phase 0; 2026-11-18 23:01:49, 23:02:06), N2, N4.

## §7 What is not claimed, and the precise remaining question

In the commission's words: "OC is already established at stage 3." "This milestone concerns the stronger
residual-component target." "A positive residual occurrence establishes neither an actual collision nor
failure of determination on R." "A negative result at stage 11 does not exclude later occurrence." "Full
authentic stage fields may be used here; this is not recovery from M6’s permitted data alone." Not
claimed: other returns (beyond the bound [S21]), twins, collisions, determination on R. Open: whether
`BlankResidualOccurrence r p` holds for some p and odd r ≥ 13 ([S21] is a lower bound, not evidence of one).

## §8 Checks by the orchestrating session (reproduced; evidence only read)

Reproduced by the session's own commands on the uncommitted tree, on 2026-11-19 from 01:25 GMT, before this
report was placed (details in the evidence file `orchestrator_process_record.md`):

- State: HEAD is the baseline and nothing is staged; of the 5,119 baseline tracked files exactly `All.lean`,
  `TheoremStatements.lean` and `verify_parity.sh` differ (2 import lines; 30 `#check` lines; the four
  prescribed edits, 6 insertions and 5 deletions); the 4,520 archive files and the author's 1,514 untracked
  files match the hash lists taken before the branch was created.
- Modules: both read line by line; each recompiled alone (exit 0, no output); `lake build
  TurmiteLean.Parity.All` printed only its completion line.
- Statements: the session's own conformance file, generated from the fixed statements: the 21 statements are
  accepted with the bare theorem names, and the nine definitions equal the fixed right-hand sides by `rfl`; of
  the 30 declarations 6 depend on nothing, 7 on {propext, Quot.sound}, 17 on all three.
- Preservation: the kernel audit and the statement listing, regenerated into scratch, are byte-identical to
  the evidence files; against the stage-9 evidence no prior signature or record is missing or changed; added:
  the 30 signatures, and 32 records (the 30 and the two auxiliaries of §6, whose types the session checked).
- Controls: the session's own 20 rejected proofs (generated from the fixed statements; no stage index
  changed), each compiled alone with diagnostics: 20 type mismatches, no timeout; none lists
  `StageAnchorFree`, `GammaCell`, `CompanionCell`, `lapSymbols`, `lapVisited`, `lapIter`, `visitedIter` or
  `visitCount`. Its companions file compiles with no output: 18 mutated statements refuted, K16's proved, none
  for K9, and `∃ p, BlankResidualOccurrence 11 p` refuted.
- What the proofs unfold: each of the 21 placed theorems was re-elaborated alone in a scratch namespace with
  diagnostics (threshold 0). `lapSymbols` is listed only for [S1] and [S6], `lapVisited` only for [S11] and
  [S12]. No theorem of `Stage11ResidualTarget.lean` lists `lapSymbols`, `lapVisited`, `lapIter`,
  `visitedIter`, `StageAnchorFree`, `GammaCell`, `CompanionCell` or `visitCount`; [S19] lists
  `AllOddCornerFreeResidual`, [S20] and [S21] list `BlankResidualOccurrence`.
- Boundary: a text scan of the scratch `.lean` files of both parties (the agent's 64, the session's 100;
  comments removed; copies of repository trees not entered) finds no stage index ≥ 12 after `lapIter`,
  `visitedIter` or `BlankResidualOccurrence` and no lap or visited-set update of a stage-11 object. The
  session's probes apply the counting rule to the stage-9 and stage-10 fields only; they inspect the reviewed
  stage-9 period, the frozen stage-10 and stage-11 itineraries and, in the frozen stage-11 tiling, the
  directed orbits of the 64 candidate half-edges and the three nearby half-edges of every half-edge at the
  cells of the box [−4, 3]² (process record, section 7); the session constructed no stage beyond 11.
- The agent's transcript up to hand-back A (340 tool calls), audited by script on a copy that was not
  displayed: each of its 193 shell commands starts with the `cd` into the repository; no tool input names a
  protected tree or the retained stage-9 replicas; the sealed directory is first named after the continuation
  message; at command position `lake` and `lean` ran with the repository in effect, except one `lean
  --version` inside its own `verify.sh` replica.

Read as evidence, not reproduced: the verifier run itself (its 227 compile lines, proof-source scan and
preserved-milestone check), the refusal rehearsal, the root `verify.sh` replica run, the agent's scope scan
and its text-only controls NC1–NC7, its dry runs, its necessity probes and its reconciliation.

## §9 Deviations (brief; details in `failures_and_reruns.txt` and `orchestrator_process_record.md`)

The agent. One rule breach, reported by itself: one message carried three tool calls (three Edit calls on its
own scratch file, in Phase 0; the brief allows one tool call per message). The harness compacted its context
once (2026-11-19 00:45 GMT); between the compaction and hand-back A it made 14 Read calls (the brief, the
sealed note, its two logs, its scope audit, two of its scripts, its conformance output, three of its evidence
files and lines 25–46 of `Stage3ResidualTarget.lean`) and continued; each of its 338 messages up to hand-back
A names the same model. Its own deviations from the brief: the 20 control sources and their 20 outputs are
bundled into one evidence file each; a second scratch `#eval` file after the build (the 34 / 22 / 8 split of
§3, not kernel-checked); [S21] takes the parity of r by the projection `h.1`; three evidence files were
replaced after their first placement (`failures_and_reruns.txt` after its N4, N5 and N6; `scope_audit.md` and
`make_scope_audit.py` after N5 and N6). Its failed and rerun commands are in §6. It removed its own two
scratch replicas of this round; no tool input of its transcript names the two retained stage-9 replicas, and
both directories are present. When the session resumed it for Phase B, the harness displayed to it the
session's notes index with the entry written after hand-back 0 (the expected verdict and the sixteen cells);
its blind classification and its Phase A results precede that display. In Phase B it stopped twice before
staging anything: first with eleven points on the three texts (nine on sentences of the session, two on its
own), then with one more point on the session's process record; all were corrected (process record, section
12).

The orchestrating session. Before the verbatim record, in thought: one begun step of stage calculation (the
stage-10 symbol on `blankEast`, 3 + 1 in `Fin 4`), disclosed in the record's header. Failed commands: its
clock helper called with the text as an argument (it waited for input and was stopped after about five
minutes; nothing was written); one `#eval` of a probe that did not elaborate (not rerun); four scratch rounds
that ended with errors and were rerun (a shape probe; the feasibility probe without the recursion-depth
option; an evaluation probe; the scratch companions file). One of its checking tools, run once on the composed
report, loaded the text of every `.lean` file under `TurmiteLean/`, the closed replay modules included, and
displayed none of it; the same line was in the tool's versions since the stage-5 round and is disclosed here
for the first time; the tool now skips those modules. Eight inexact statements of its own, each corrected in
the next log entry or message: seven in its clock log (six stated a time, a count or a check result before a
command had displayed it; one mislabelled a count) and one in a status message to the author (nineteen for
eighteen refuted mutated statements). In the agent's returned text it inserted sixteen blank lines around the
headings and the code block and, after the agent's first Phase B stop, applied the two replacements that the
agent proposed for its own lines (one line of §5 became two; one line of §6 was reworded); it changed nothing
else there and appended §8, §9 and the Attribution.

## Attribution

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating
Claude Fable 5.2 session. The subagent returned the title, the Status and §1–§7 as text in its hand-back; the
orchestrating session inserted the blank lines, applied the two replacements that the subagent proposed in
Phase B, wrote §8 and §9 and placed the file.
