# Brief — M2 shifted records and terminal sliding: Phase 5, continuation after the stop at step 1

Your stop was right, and the fault is mine (my failure 14, `IN5b/my_failures_item_14.txt`): after building my
staging tree I made it read-only, which set its files to mode 444 and its directories to 555, against my own brief.
Nothing was placed. This brief continues `IN5/brief_pts_phase5.md`: everything in it stays in force except what is
changed here. Git stays READ-ONLY; no `git add`, no `git commit`.

## What changed
1. Your third reading is accepted: no MATERIAL finding, two WORDING findings. Since nothing was placed yet, I apply
   both before the placement, in FOURTH versions of the evidence README and of the commit message (the nanoda README
   keeps its third version). My decisions are in `IN5b/session_decisions_on_pass3.txt`; the fourth versions are in
   `IN5b/texts/`; their diff against the third versions is `IN5b/changes_v3_to_v4.txt` (three replacements: P3-1,
   P3-2, and "the first, the second and the third versions" in the README's `process/` entry).
2. THE STAGING TREE IS NEW: `ST` = `SP/pts_stage_2` (the tree `SP/pts_stage_1` is superseded; use nothing of it).
   Its files are mode 644 and its directories 755; I have not made it read-only. Beside the files of the first tree
   it holds the fourth versions as `EV/README.md` and `EV/process/commit_message.txt`, the third versions under
   `EV/process/third_versions/`, `EV/process/changes_third_to_fourth.txt`, `EV/process/make_v4.py`,
   `EV/process/session_decisions_on_third_reading.txt`, this brief as
   `EV/process/briefs/brief_phase5_continuation.md`, `EV/process/briefs/my_failures_item_14.txt`, and a later
   snapshot of my clock log. Its manifest's sha256 is in my message.
3. `IN5b` = `SP/pts_inputs_phase5b` (read-only): this brief; `my_failures_item_14.txt`;
   `session_decisions_on_pass3.txt`; `texts/` (the fourth versions of the README and of the commit message);
   `changes_v3_to_v4.txt`.

## What you do, in this order
- **Step 0c — a fourth reading, limited to the three replacements** (scratch only, BEFORE any placement): read the
  three changed passages of `IN5b/changes_v3_to_v4.txt` in the fourth versions against the sources and against the
  commit as it will be after this phase, and check that `IN5b/session_decisions_on_pass3.txt` describes them truly.
  Write `A/review_of_session_texts_pass4.txt` (findings P4-1, …, MATERIAL or WORDING, counts at the end; if there is
  none, say so). A MATERIAL finding stops everything: place nothing and hand back. WORDING findings are recorded and
  reported to the author; the texts are not changed again.
- **Step 1** as in the Phase 5 brief, on the new tree `SP/pts_stage_2` and its manifest, with these comparisons: the
  staged report equals `A/main_text_v3.md`; the staged `EV/README.md` and `EV/process/commit_message.txt` equal the
  two files of `IN5b/texts/`; the staged `EV/nanoda/README.md` equals `IN5/texts/nanoda_README.md`. Write a new
  check script under a new name (nothing in `A` is edited in place).
- **Step 2** as in the Phase 5 brief, from the new tree:
  1. `cp -n SP/pts_stage_2/place/docs/m2_plateau_terminal_sliding_report.md REPO/docs/m2_plateau_terminal_sliding_report.md`
  2. `cp -R -n SP/pts_stage_2/place/docs/m2_plateau_terminal_sliding_evidence/. REPO/docs/m2_plateau_terminal_sliding_evidence/`
  (full paths written out; each alone in its command and in its message).
- **Step 3** as in the Phase 5 brief, with two additions to your tree: `process/review_of_session_texts_pass4.txt`;
  and in the addendum, beside what the Phase 5 brief lists: your stop at step 1 with its cause; my failure 14, quoted
  from `IN5b/my_failures_item_14.txt` as given, after the thirteen items of `IN5/my_failures.txt`; and the counts of
  your FOUR readings by class.
- **Steps 4, 5 and 6** as in the Phase 5 brief. In Hand-back 5 add the fourth reading (counts; each finding in one
  line).
