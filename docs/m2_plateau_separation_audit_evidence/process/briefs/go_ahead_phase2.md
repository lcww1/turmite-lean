# Go-ahead for Phase 2 (M2 plateau separation audit) — from the orchestrating session

Phase 1 is accepted. `OPEN/brief_psa.md` stays in force (paths, rules 1–14), with the changes below. New read-only
folder `IN2` = `SP/psa_inputs_phase2`: this file; `sealed_note_psa.md` (my own note, written before I briefed you
and before your pass existed — it is now open to you); `append_growth_clock_v2.md` and `append_plateau_v2.md` (your
drafts with my edits).

## What my review of Phase 1 found
1. Conduct: my script audit of your transcript (79 tool calls; counts and shortened command heads only) found no
   message with more than one tool call, no Lean or Lake run, no network, no repository write, and one command with
   a second `cd` — the B2 that you reported. B1 (five scratch names containing "reports") is yours to keep as logged.
2. Your frozen pass (`A/paper_pass_blind_v2.md`, sha256 `fe2fa326…39ea`): my own citation script finds 82 tagged
   quotations and no failure. I read the pass in full, checked A.3, A.6 and A.7 on paper, and read the statements of
   `visitCount_toggleOn`, `lapSymbols_toggleOn`, `gammaCell_lap_confined`, `changeMask_visitCount_zero`,
   `changeMask_visitCount_lap_zero`, `changeMask_not_companion` and `stageRecord_changedField` in the sources. I
   concur with verdict B and with Theorem E. For A.8: I read `rank_rises`, `bracket` and `tour_mono` in full in the
   previous milestone; the sketch is sound.
3. Against my note: we agree on the reduction, on the obstruction and on what the clock adds, EXCEPT that I did not
   find the end margin (Theorem E) or the parity of a run's ends — both are yours. My note has the witness's lap
   only at k ≥ i+2 (I had not read `gammaCell_lap_confined` or the Π domain); your k ≥ i+3 stands. My note calls
   "consecutive odd returns never collide" possibly new; your pass shows it is the earlier K10.
4. Your drafts of the appended sections are accurate; my quotation check passes on both. My edits (the bytes to
   append are the `IN2` files): the date 2026-11-26 in both headings; in (a), one sentence on the singleton case
   (on paper it does not occur for m ≥ 1, by `discovery_tour_even`); in (c), "The orchestrating session read that
   file and made a byte copy of it (…), kept as `docs/m2_plateau_separation_audit_evidence/codex_review_RESULT.json`;
   the subagent read the copy, not the original. Neither opened anything else in the review folder."; the path of
   the copy in the plateau section's tag paragraph; and a closing sentence in each saying what I edited. I confirm
   the facts about me: I read the original `RESULT.json` (once, by `cat`, with its sha256) and copied it for you; I
   opened nothing else in that folder. The copy will be placed in the evidence folder before the commit.
5. `ZeroWorkBound 0`: keep it out of the appended section (the commission names `TimeAreaBound 0` only); put your
   separate argument into the report's appendix as a paper remark, with its dependence on A.8 stated.

## Rule changes for Phase 2
- Rule 10 becomes: you may change exactly two existing files, each by ONE append (step 2), and nothing else in the
  repository. No new repository file in this phase.
- Every command that writes into the repository is ALONE in its command apart from the leading `cd`.

## Phase 2, step 1 — reconciliation (scratch)
Read `IN2/sealed_note_psa.md`. Write `A/reconciliation_note.md`: point by point, where my note and your pass agree,
where they differ and which is right, with the source; whether anything in my note changes your pass (if you now see
an error or a gap in your pass, say exactly where — do NOT edit the frozen file); and whether my note's last
section ("what would be genuinely different": a backward analogue for the last laps before T_j; the counting
constraint that every cell of the first laps is departed ≡ 0 mod 4 times over the interval) adds anything that
survives scrutiny — if not, say why, briefly.

## Phase 2, step 2 — the two appends, pinned
First check my edits as adversarially as you checked your own drafts (your quotation script on both `IN2` files,
with the review JSON read from `OPEN/codex_review_RESULT.json`; read the changed sentences). If you find a
MATERIAL fault (false, unsupported, a failing quotation, a claim beyond the commission's corrections), do NOT
append: STOP and hand back. A preference of wording is not a reason to stop: note it.
Then, each by ONE script run, alone in its command, opening the report in append mode and writing once:
- `REPO/docs/m2_growth_clock_integration_report.md`: before 57,755 bytes, sha256
  `406c8ffc868f09fd10c24bc009ffe593c166a7ce6e815dafd20e138092169492`; append exactly
  `IN2/append_growth_clock_v2.md` (10,973 bytes, sha256
  `55e318b5055cdfa0d100a34ea4eb860e16311b3a1484cc75654059ca69a230d0`); after: 68,728 bytes, the first 57,755 with
  the old sha256, the rest with the section's.
- `REPO/docs/m2_plateau_reduction_report.md`: before 22,822 bytes, sha256
  `2c2488c283c24a117819fc5505be0beec3bd4a2c546b937bcf85f7e9b83b751d`; append exactly `IN2/append_plateau_v2.md`
  (8,836 bytes, sha256 `131667f250d22bbb7c3c5e37fa50ace0593229b46413f36e112bea821a689c94`); after: 31,658 bytes,
  the first 22,822 with the old sha256, the rest with the section's.
The script checks before, appends, checks after and prints the new sha256; it rewrites, copies over, moves or
chmods nothing. If the harness refuses it: rule 11.

## Phase 2, step 3 — the paper report, as a DRAFT in scratch: `A/psa_main_v1.md`
(The repository file will be `docs/m2_plateau_separation_audit_report.md`; your scratch name must not contain the
word "report".) Commission section 9 governs. Requirements:
- MAIN PART, concise (aim at 120 lines or fewer): a header (branch, baseline, commission, evidence folder
  `docs/m2_plateau_separation_audit_evidence/`, who wrote what: your blind pass, my note, the reconciliation); a
  Summary of at most six numbered items leading with the verdict; the exact principal target; the table of
  load-bearing implications with status; the field / domain / timestamp analysis; what the plateau clock
  contributes beyond older results; the verdict B with what it excludes and what remains possible; the first
  unsupported implication and the smallest remaining gap; the ONE next Lean theorem with exact premises and its
  proof dependency outline (statement as a Lean code block; say that it is not begun); a short section on the
  appended corrections (what was appended where; the Codex review: read, not reproduced); "Not checked".
- APPENDIX: the paper proofs (A.1–A.8) in full; the observation rules O1–O3; the remark on `ZeroWorkBound 0`; and
  a paragraph "After reconciliation" from step 1.
- Status discipline: separate kernel-checked inherited statements, new paper proofs, conditional claims and
  conjectures, each labelled; declaration names with `[M2:path:line]` tags for every load-bearing citation; nothing
  is called proved in Lean that is not a declaration at the baseline; Theorem E and all its corollaries are PAPER
  statements. State plainly: the principal target is NOT proved; determination on R is neither proved nor refuted;
  Theorem E restricts the position of a collision in its run, not the observability of its witness; a certified
  alternative is not an actual return and is not a counterexample on R; no polynomial or exponential duration bound
  separates returns.
- The remark that `singleton_return`'s hypothesis is never satisfied for m ≥ 1 is a paper remark; say what it does
  and does not change (no Lean statement changes; the lemma is vacuously true there).
- No date of commit, no commit hash (the report is part of the commit).
Run your citation check on the draft (`A/cite_check_main_v1_out.txt`).

## Hand-back 2 (concise)
First line `PHASE 2 COMPLETE: reconciliation written; two sections appended; report drafted in scratch; nothing
staged` or `STOPPED: …`. Then: the reconciliation's findings in a few lines (any change to your pass?); the result
of your check of my edits; the two appends (sizes and sha256 before and after, prefix checks, stamps of the
outputs); the report draft's path, lines, bytes, sha256 and citation-check result; failures, breaches and harness
displays with clock readings; what you did NOT do.
