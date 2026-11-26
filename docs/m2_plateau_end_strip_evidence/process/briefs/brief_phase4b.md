# Brief — M2 plateau end strip: Phase 4b (your second reading, limited to the changes; then the placement)

Your first reading is accepted: all 41 findings are applied as you proposed or in substance, except F39 (the
Attribution line stays, as the author's standing formula; it is recorded as decision 11 of the completion record,
and I shall put it to the author). `OPEN/brief_pes.md` stays in force (paths, rules 1–16). New read-only folder
`IN4B` = `SP/pes_inputs_phase4b`: this file; `texts_v2/` (the second versions of my five texts);
`changes_v1_to_v2.txt` (every change, as old/new blocks in the order applied); `place/` (the staging tree: my files
at their repository-relative paths) with `MANIFEST.txt` (sha256, size, path, source — its own sha256 is in my
message); `support/` (the plan, my clock log, my transcript audits, my state check before the final placement);
`my_failures_after_phase3.txt`.

## What I did with your findings
- Report: F01–F19 applied. Beyond your proposals: the summary sentence of F03 now reads "The differences from the
  commission's wording that the two parties found are listed in section 6."; section 6 (e) also records the
  correction of your placed table's row for `tour_H4_mono` (your note S1; the table is not replaced); F13 is applied
  to the second corollary as well; F18's sentence begins "The sources of the six closed Replay modules were displayed
  to neither party" (I checked your 14 commands that name a Replay module: they count or exclude by name).
- Completion record: F20–F26 and F41 applied; in addition two table rows (the Phase 4 brief and your hand-back), a
  paragraph on what your first reading found in my texts, three further slips of mine, the extension of decision 11
  and a new decision 12 (the placed table corrected in the report, not replaced).
- Evidence README: F29–F31 applied; F27 and F28 by adding the files to the plan (`process/first_versions/`,
  `process/changes_first_to_second.txt`, `process/failscan.py`, `process/make_audits_file.py`).
- Nanoda README: F32–F37 applied as proposed.
- Commit message: F38 and F40 applied; the EndStrip item now begins "each of the following for m > 0 unless said
  otherwise".
- Your point on `IN4/support/check_after_phase3_output.txt` is right: my brief called it the check of 22:29:21, and
  the file was the re-run of 22:37:36; it is among my slips in the record.

## Step 1 — the second reading, limited to the changes (scratch only)
By a script: applying the blocks of `IN4B/changes_v1_to_v2.txt`, in order, to each text of `IN4/texts` must give the
text of `IN4B/texts_v2` (so nothing else changed). Read every NEW block as an adversary, with checks (a) to (g) of
the Phase 4 brief; where a block applies a finding of yours with other words than you proposed, or adds something you
did not propose, check it as new text. Run your quotation check on the report's second version. Write
`A/review_of_session_texts_pass2.txt` (findings numbered P2-1, …, classed MATERIAL or WORDING, with replacements;
what you checked and found correct; what you could not check).
STOPPING RULE: if you have a MATERIAL finding, STOP here: nothing is placed; hand back
`STOPPED: material finding in the second versions` with the findings. WORDING findings are written into your file
and into the hand-back, and you go on to step 2.

## Step 2 — the staging tree against its manifest (read-only)
By a script: every line of `IN4B/MANIFEST.txt` has its file under `IN4B/place/` with that sha256 and size, mode 644;
`place/` holds no other file; the manifest's own sha256 is the one in my message; the five texts in `place/` are
byte-identical to `IN4B/texts_v2/` (the report as `docs/m2_plateau_end_strip_report.md`; in the evidence folder
`README.md`, `nanoda/README.md`, `process/completion_record.md`, `process/commit_message.txt`); no destination of
the manifest exists in the repository yet. If anything differs, STOP.

## Step 3 — the placement of my files (two commands, each alone in its command)
  `cp -n IN4B/place/docs/m2_plateau_end_strip_report.md REPO/docs/m2_plateau_end_strip_report.md`
  `cp -R -n IN4B/place/docs/m2_plateau_end_strip_evidence/. REPO/docs/m2_plateau_end_strip_evidence/`
(written out with the absolute paths). Then, by a script: every manifest file is in the repository with its sha256,
size and mode 644; directories 755; the 86 files that were in `EV` before are unchanged (compare with a hash list
that you take BEFORE the two commands); `EV` now holds 86 + the manifest's evidence files. If a file is missing or
differs, STOP: do not copy again and do not overwrite.

## Step 4 — your last files (each `cp -n` alone in its command; nothing placed is overwritten)
- `A/review_of_session_texts_pass1.txt`, `A/review_of_session_texts_pass1_v2.txt`,
  `A/review_of_session_texts_pass1_v3.txt` and `A/review_of_session_texts_pass2.txt` → `EV/process/` under those
  names;
- `A/failures_and_reruns_addendum.txt` → `EV/process/failures_and_reruns_addendum.txt`: every failed or repeated
  command, breach, deviation, late disclosure and harness display AFTER the end of Phase 3, by party — yours from your
  logs, with clock readings (the compaction, the two tool calls in one message, the in-place edits, the search-tool
  failure, the rehearsal script's working directory, anything of this phase); mine from
  `IN4B/my_failures_after_phase3.txt`, quoted as given and marked "as stated by the session"; and your note S1 on the
  placed table's row. Generated by a script, which you place beside it as
  `EV/process/make_failures_and_reruns_addendum.py`;
- snapshots of your three logs: `A/clock.txt` → `EV/process/subagent_clock.txt`, `A/conduct.txt` →
  `EV/process/subagent_conduct.txt`, `A/failures.txt` → `EV/process/subagent_failures.txt`. Write your log lines for
  the steps so far BEFORE you copy; what you log afterwards stays in scratch.

## Step 5 — the inventory, LAST (one command, alone)
`python3 -I REPO/docs/m2_plateau_reduction_evidence/process/make_inventory.py REPO/docs/m2_plateau_end_strip_evidence
REPO/docs/m2_plateau_end_strip_evidence/evidence_inventory.txt` (absolute paths). Nothing is added to `EV` after it.

## Step 6 — the path list and the state check (read-only), then STOP
`A/paths_to_stage.txt`: the repository-relative paths to commit, one per line, sorted — the two modified tracked files
and every new file that is not the author's (take them from `git --no-optional-locks status --porcelain
--untracked-files=all` and `git diff --name-only`; the author's `backups/` and `docs/postrelease_*` entries are NOT
in the list). Report its line count and sha256, the number of files in `EV`, the inventory's line count and sha256,
`git status` (nothing staged), the report's first 34,059 bytes unchanged. NO `git add`, no commit: they need a
further go-ahead that pins the path list and the message.

## Hand-back 5 (concise)
First line `PHASE 4b COMPLETE: second reading without material finding; files placed; inventory made; nothing
staged` or `STOPPED: …`. Then: the second reading's findings by class (each in one line; a MATERIAL one in full);
the manifest check; the two placement commands with their clock readings and the check after them; your last files
with sizes and sha256; the inventory; the path list; the state check; failures, breaches, compactions and harness
displays with clock readings; what you did NOT do.
