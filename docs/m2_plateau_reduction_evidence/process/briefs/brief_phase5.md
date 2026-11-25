# Brief — M2 plateau reduction: Phase 5 (last reading, placement of the final files, inventory; then, on my go-ahead, the one commit)

Phase 4 is accepted: your 33 findings were verified and applied as you proposed, except one (below). The earlier
briefs stay in force (paths, rules 1–16, the Phase 3 rule changes). Git stays READ-ONLY until step 6, which starts
only on a separate go-ahead from me. Nothing here authorises a push, a tag, an amend or any network use.

New read-only folders: `IN5` = `SP/pr_inputs_phase5` (this brief, `second_versions_note.md`), `PLACE` =
`SP/pr_final/place` (the final files of mine, at their repository-relative paths), with its manifest
`SP/pr_final/PLACE_SHA256SUMS`.

## What I did with your findings
- Applied as proposed: 1–29 and 31–33. I verified the facts behind them myself (the stamps 20:27:04, 21:16:57,
  21:20:09 and 21:36:46; the 18,350 declarations and 93 helpers of the earlier Codex audit; the name of the one
  private constant).
- Finding 28: the file now exists — my state check of 22:37:27 GMT, kept in full as
  `process/check_before_final_placement_output.txt`; the record cites that run and says that later runs are in my
  hand-back to the author.
- NOT applied as proposed: finding 30. The Attribution line is the author's standing formula for these
  milestones, and I do not reword it; the body of the message now carries your division-of-work paragraph
  (finding 29), and the record says in its decision 11 that you found the formula too broad, what you proposed,
  and that it was kept.
- My own additions, which you have not read: listed in `IN5/second_versions_note.md`.
- B6 and your corrections of your Hand-back 3 are in the record (section 5).

## Step 0 — your last reading (scratch only)
(a) By script: for each of your findings 1–29 and 31–33, the proposed replacement text stands in the second
version (`PLACE/docs/m2_plateau_reduction_report.md`, `PLACE/docs/m2_plateau_reduction_completion_record.md`,
`PLACE/docs/m2_plateau_reduction_evidence/process/commit_message.txt`,
`PLACE/docs/m2_plateau_reduction_evidence/nanoda/README.md`) and the replaced text is gone (line wrapping may
differ: compare with white space normalised). The first versions are under
`PLACE/docs/m2_plateau_reduction_evidence/process/superseded_first_versions/`.
(b) Read every addition of mine listed in `IN5/second_versions_note.md` as you read the first versions.
(c) If you find a MATERIAL fault (false, unsupported, a wrong figure or time, a missing disclosure): STOP and hand
back with the fault and your exact replacement; place nothing. Wording preferences: note them and go on.

## Step 1 — placement of my final files (each command ALONE; new files only; nothing overwritten)
Preflight: none of the five destinations exists. Then exactly these five commands, one per message:
1. `cp -n PLACE/docs/m2_plateau_reduction_report.md REPO/docs/m2_plateau_reduction_report.md`
2. `cp -n PLACE/docs/m2_plateau_reduction_completion_record.md REPO/docs/m2_plateau_reduction_completion_record.md`
3. `cp -R -n PLACE/docs/m2_plateau_reduction_evidence/nanoda REPO/docs/m2_plateau_reduction_evidence/nanoda`
4. `cp -R -n PLACE/docs/m2_plateau_reduction_evidence/orchestrator_checks REPO/docs/m2_plateau_reduction_evidence/orchestrator_checks`
5. `cp -R -n PLACE/docs/m2_plateau_reduction_evidence/process REPO/docs/m2_plateau_reduction_evidence/process`
(with the paths written out in full). Then verify every placed file against `SP/pr_final/PLACE_SHA256SUMS` (path
by path; count), and that every placed file has mode 644 and no directory or file is a link.

## Step 2 — your own last files (each copy alone; new files only)
Into `REPO/docs/m2_plateau_reduction_evidence/process/`: `review_of_session_texts.txt` (your Phase 4 findings,
unchanged: sha256 `fd1de8095e6a30cbdc38f744a37bc8a0da95ff6e33debfc23d7c1d23404227be`), and snapshots of your three
logs as `subagent_clock.txt`, `subagent_conduct.txt`, `subagent_failures.txt` (taken at one moment; say in the
addendum which moment). Into `REPO/docs/m2_plateau_reduction_evidence/`: `failures_and_reruns_addendum.txt` and
its generator `make_failures_and_reruns_addendum.py`, regenerated so that the addendum covers your logs up to the
snapshot and says that the commit step follows it.

## Step 3 — the inventory, LAST
`python3 -I REPO/docs/m2_plateau_reduction_evidence/process/make_inventory.py
REPO/docs/m2_plateau_reduction_evidence REPO/docs/m2_plateau_reduction_evidence/evidence_inventory.txt` (alone in
its command; the destination must not exist before). One line per file of the evidence directory other than the
inventory itself: SHA-256, size, relative path. Then check, read-only: the inventory's line count equals the
number of other files; no file with a forbidden suffix (`.lean`, `.olean`, `.ilean`, `.ndjson`, `.DS_Store`), no
link, no executable bit; list the top-level entries with counts.

## Step 4 — state check and STOP
`git --no-optional-locks status --porcelain`; `git diff --name-only` (the two authorised files only); nothing
staged. Write `A/paths_to_stage.txt`: every path to be committed, one per line, repository-relative — the two
modified files and every new file (`git ls-files --others --exclude-standard`, minus the author's `backups/` and
`docs/postrelease_*` entries); display its line count and the count per top-level directory. Then STOP and hand
back (Hand-back 5a): first line `PHASE 5 STEPS 0-4 COMPLETE: final files placed; inventory made; nothing staged`
or `STOPPED: …`; the result of step 0; what was placed, with counts; the inventory's line count and sha256; the
path list's line count and sha256; failures, breaches, displays; what you did not do. Do NOT stage or commit.

## Step 5 — (mine) my check of the final tree; I then send the go-ahead with the pinned path list and message.

## Step 6 — only on that go-ahead: ONE staging command and ONE commit command
(i) `git -C /Users/liamwelsh/Claude/turmite-lean add -- <every path of the pinned list, written out>` — one
command, alone, explicit paths only: no `-A`, no `.`, no directory, no pathspec file option. (ii) Read-only:
`git diff --cached --name-status` must show exactly the pinned paths (the two `M` and the rest `A`) and nothing
else; `git status --porcelain` must show the author's 17 entries still untracked. If anything differs: STOP, do
not commit, do not unstage; report. (iii) `git -C /Users/liamwelsh/Claude/turmite-lean commit -F <the pinned
message file>` — one command, alone; no other option; no amend. The message file ends with the Attribution line,
a blank line and the two Co-Authored-By lines; if the harness shows you an attribution reminder, log it and
change nothing. (iv) Read-only: `git log -1 --format=%H%n%P%n%s`, `git show --stat --format= HEAD | tail -1`,
`git status --porcelain | wc -l`. Hand back (Hand-back 5b) with the commit hash, its parent, the stat line, and
every failure, breach and display. No push, no tag, no second commit.
