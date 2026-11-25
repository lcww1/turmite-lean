# Reconciliation note, Phase D pass 2

Parties: the coordinator (sealed notes v1–v4, written before pass 1) and the subagent (pass 1, frozen, sha256 d031870b…).

**The coordinator's view had, and pass 1 lacked:**
1. The kernel-checked exponential baseline: the integrated `confined_prefix` and the library's `equal_visited_returns_duration_lt`, with its corner-excluded variant for collision pairs. Pass 1 had it on paper only.
2. The bridge: a zero gap is a run of returns with one stored visited set, so every `BlankReturnDataEq` pair lies inside one zero gap.
3. The native open statement (EV), a polynomial strengthening of an existing M2 theorem, and the plateau reduction as a formal next theorem.
4. Positivity from `returnTime_lt` instead of the M5-only lap residue; the tour ceiling as one short lemma from the integrated `tour_piece`.

**Pass 1 had, and the sealed notes lacked:**
1. A sourced reason why the collision pair is no candidate for the M2 statement: the frozen-rotor lemma with the M5 report's "ages 1 and 3" gives different rotor fields (v1 assumed different visited sets without a source).
2. The one-way observation bridge: the View is a function of the M6 permitted data at an odd return (paper).
3. The cubic time bound T_N < 2N(2N+2)² (M5-only lemmas), making (ML), the coordinator's W, equivalent to growth in both directions.
4. A tagged 62-row classification; the ambiguity of the 36 report's "original suffix bounds".

**Changed, and why.** The baseline rests on the two kernel-checked statements, with the paper steps named. The gap identification and its converse were tested; the converse needs the return pose (a positive return is never a first-hit time). The recommendation moved from "no next theorem; narrowed gap (PE)" to the plateau reduction, with NO new dynamical content, and (EV) as the single open inequality: provable now from named results and needing no M5-only lemma, it puts the open problem on a theorem the M2 owns. Positivity replaces the residue where it suffices. The "76 returns per cell" estimate is not used. The four-cell-pair remark is left out: no citable statement identifies the M5 edge parity with `historyParity`.

**Remaining differences.**
1. I do not call the logarithmic area bound the first unconditional growth bound on the M2: I did not search the library.
2. v1's measured per-plateau claims were not checked by me and are not used.
