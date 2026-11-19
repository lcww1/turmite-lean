# Reconciliation (Phase A, step 3b) — milestone m6-stage13-residual-components

Working note of the Claude Opus 5.5 subagent, not the report. It compares my Phase-0 derivation (A/own_classification.md,
sha256 ce076959ab74df1fae8216c077f5e86e9b307f5d438d43aea635effcd7c38bb1, hashed and made read-only at 20:27:34 GMT; my
scratch files own_eval.lean/.out, own_eval14.lean/.out, gate_proof.lean) with the fixed statements
(SEALED/statements_s13.md, sha256 ad860db9…e5c9) and the sealed note (SEALED/sealed_note.md, sha256 82dcf490…e608),
which I first listed at 20:37:02 GMT, after my hand-back 0.

Mechanical comparison: A/reconcile.py (python3 -I; it prints the twelve files it opened: my six Phase-0 files, the two
sealed files and the four repository sources BlankEarlyStages.lean, BlankStage89.lean, BlankStage1011.lean,
Stage3Components.lean). Run 1 (20:40:11) exited 1 on ONE item because of a bug of my script (FA1: the cells of the
eight half-edges of the loop were compared as a list with repetitions); its output is kept as
A/reconcile_output_run1_failed.txt. Run 2 (20:40:43), after the fix, exit 0: 17 AGREE, 13 FORM, 0 DIFFER
(A/reconcile_output.txt).

Agreement in content at every item:
- fields: my stage-12, stage-13 and stage-14 fields (own12/gateStage12, own13/gateStage13, own14) equal the fixed [D3],
  [D4], [D8] at every cell of [-30, 30]^2, all lists lying inside the box and every if-chain ending in `else 0` (so all
  are 0 outside it); my two symbol lists equal [D1] and [D2] as sets;
- periods: the stage-12 and frozen stage-13 periods are `blankCoreTrace` ([S3], [S8]), length 4 with first return
  ([S4], [S9]); the frozen stage-14 period is `blankEastTrace` ([S31], [S32]);
- visit counts: 1 on `blankCore` at stages 12 and 13 ([S5], [S10]), 1 on `blankEast` at stage 14 ([S33]), 0 elsewhere;
- visited sets: my kernel-checked right-hand sides equal those of [S11] and [S12]; V12 = V13 = V11 (34 cells);
- odd cells [S13], cells of Gamma13 [S14], odd cells off Gamma13 [S15] (= `blankOne12`), corners [D5]/[S16];
- the component of the candidate: my gateComponent equals `loopHalfEdges (0, 2)` ([S17]) as a set; my eight survivors
  are the eight half-edges of [S43];
- the exclusion of the other 88 ([S27], [S28]): all within the four entries of [D7] (my distances k = 0..3), each by
  w.2 < 0 or an even cell, a cell of Gamma13 or a corner; my split 8 / 48 / 12 / 28 equals the note's (my 28 by first
  clause: 10 corners, 9 unvisited-and-even, 5 even, 4 Gamma13);
- stage 14: cells of Gamma14 = `blankEast` ([S34]); no attachment site and no companion cell ([S35], [S36]); the two
  lookahead conditions on the four cells of the loop ([S37], [S38]);
- gate decision: both opened (mine recorded 20:17:04 GMT; the note's 19:14:01 GMT); expected verdict: A in both.

Differences of FORM only (no content):
1. representative: my gate candidate <(-1, 1), north>, the fixed [D6] `stage13Candidate` = <(0, 2), south>, another
   half-edge of the same loop (both are in `loopHalfEdges (0, 2)`);
2. list and if-chain orders of [D1]-[D4], [D8] against mine;
3. the visit-count statements: [S5], [S10], [S33] read `if x ∈ <list> then 1 else 0`, mine read a count in a list;
4. [S27] is stated through [D7] `stage13Nearby p` = [p, cross p, cross (I p), cross (I (cross p))], which are my
   alternating distances k = 0, 1, 2, 3 in this order;
5. the fixed statements add, beyond my witness, the complete answer at stage 13 ([S28], [S43]).
The route of the amendment A1 for [S35] (the reviewed `exchanged_iff`, Lap.lean:153) is the route of my Phase-0
scratch F6 (the criterion), so the module will not form the symbol after lap 14 anywhere.

Conclusion: my derivation and the fixed statements AGREE; both gates opened; I proceed with step 4. No point needed a
kernel-checked settling `example`.
