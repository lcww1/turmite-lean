# Reconciliation: the agent's blind reconstruction against the sealed fixed statements (working note)

Inputs: `A/own_reconstruction.md` (read-only, sha256 b14d148960b5f4000649710db487b69f5dde8352563560fdbfdf493aaf8c8e9a,
sealed 2026-11-17 20:04:59 GMT), its scratch evaluation `A/own_eval.lean` / `A/own_eval.out` (round 2), and
`SEALED/statements_s9.md` (sha256 fece794badb01232de6ddb5cb06ff7a16260d206b00f43b8db1ca96bb83fa62d, first listed
20:05:06) with `SEALED/sealed_note.md` (sha256 72b862e5b10c2fdd1ac204effdd3785fbe53ca269d45fe74c9134c335f5c39f8).

Mechanical comparison: `python3 -I A/reconcile.py <statements_s9.md> <own_eval.lean> <own_eval.out>`, run at
20:06:23, exit 0; output `A/reconcile.out`: 48 sealed blocks parsed (7 D, 41 S), 12 evaluation values parsed,
28 items compared, 28 AGREE, 0 DIFFER:

- cells and half-edges: [D1] = my core list and [D2] = my ring list (same order); [D6] = my stage-0 itinerary at
  indices 0-3; [D7] = my stage-2 itinerary at indices 0-19;
- fields: the bodies of [D3], [D4], [D5] equal those of my f1, f2, f3 after renaming my list names
  (`coreCells` -> `blankCore`, `ringCells` -> `blankRing`);
- traces and laps: [S4]-[S7] (indices 0-4 / 0-20, closure included) and the lengths 4, 4, 20, 4 of [S8]-[S11];
- visit counts: [S14] (my positive stage-2 counts on the 9 x 9 box: 2 on [D1], 1 on [D2]); [S12], [S13], [S15]
  (each core cell once in the period, no other cell);
- verdicts: [S36] (right rotors at stage 2 exactly on the core), [S37] (count 2 at (-1, 0)), [S38] (the stage-2
  itinerary at indices 5-9), [S39] (the three cells unvisited in V_2, count 1, symbol 0), [S40] (the graze at
  (-1, 1) on its south side), [S41] ((-1, 0) even at stage 3 and on the stage-3 lap); also [S31] (the odd cells of
  stage 3 on the box are exactly [D2], each with stage-3 count 0), [S32] (no witness at stages 0, 1, 2 on the box)
  and [S33] (4 + 4 + 20 = 28).

Not covered by the script, compared by reading:
- [S22] (V_2 = the core): agrees with my item (c).
- [S23] (the cells of Γ_3 are exactly the core): agrees with my item (d).
- [S24]-[S30] (the witness (-1, 1), symbol 1, all four sides off Γ_3): my item (e) offered the same cell.
- The sealed note's N0 ("correct but partial"; lap 2 passes EACH core cell twice), N1 (conventions) and N2
  (stages) agree with my items (a), (b), (f). My clause-2 verdict ("confirmed with an addition") is the same
  finding.

Points of my reconstruction that the statements do not decide (recorded, not discrepancies):
- the reading of "the origin vertex" as (-1/2, -1/2) — [S36] states the core cells formally; the vertex is prose;
- V_3 (16 cells) — no fixed statement mentions it; nothing below uses it;
- the brief's citation "record lines 61-63" for the description, which sits at record line 59 (commission
  line 53) — a slip of form in the brief.

Conclusion: no disagreement anywhere; no scratch `example` was needed to settle a point; the fixed statements
are taken as they are. The box evaluations are a guide only: they cover 81 cells; the kernel-checked theorems
must and will cover every cell.
