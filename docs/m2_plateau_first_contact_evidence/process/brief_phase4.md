# Phase 4 — second reading of my changes, placement, the one commit (plateau first-contact paper audit)

From the orchestrating session. The rules of the Phase 1 brief stay in force, with the repository writes that this
brief names (two placements, one `git add`, one `git commit`), each ALONE in its command and ALONE in its message.
`IN4` = `SP/pfc_inputs_phase4` (read-only). The go-ahead message gives the staging directory `STAGE`, the sha256 of
its `MANIFEST.txt` and of my path list; this brief cannot carry them, because it is itself part of the staged tree.

## What my audit of Phase 3 found, and what I did with your findings
- Script audit of your transcript copy since 10:21: 75 tool calls; one message with two Edit calls (your conduct item
  9); no error-flagged result; no Lean or Lake run, no network, no git mutation, no write outside `A`. The repository
  was unchanged since the append.
- The report: I replayed your 23 replacements on v6 and obtained v7 byte for byte (sha256
  `1912a7151a85d45755a9b8c81be9e4fa1c6416fc93e0d76361ebe94e136cead3`), read every replacement (F1 to F7, P1 to P3 and
  the trims) and accept them all; my citation check of v7: 46 tagged quotations, 0 failures. v7 is the report.
- My two texts: M1 to M4 are right and are corrected; W1 to W9 and W11 to W16 are applied (W1 and W15 adapted,
  because in this phase YOU place the files, from my staging tree); W10 is taken into the plan (the sources you
  named, your claims pass over v7, `make_main_v7.py` and its output). M5, the Attribution line, is kept verbatim and
  goes to the author as your finding. The second versions are `IN4/texts_v2/evidence_README.md` and
  `IN4/texts_v2/commit_message.txt`; `IN4/session_changes_after_review.txt` holds the two unified diffs from the
  versions you read and says which finding each change answers.

## Step 0 — second reading, limited to the changes
Read `IN4/session_changes_after_review.txt` and the changed sentences in their context in the two second versions.
Check that each change says what you can verify (your own steps, logs and files; the sources; the report) and that
the forward statements will be true when the folder is committed: that you read these changes before placing the
folder, that you placed the report and the folder from my staging tree, that you make the one commit on my go-ahead.
Write `A/review_of_session_texts_pass2.txt`: MATERIAL and WORDING findings as before. A MATERIAL finding: STOP and
hand back; place nothing. WORDING findings: record them and go on (they are reported to the author; the texts are
pinned and are not changed again).

## Step 1 — verify the staging tree before using it
With a script of yours (reading only): `STAGE/MANIFEST.txt` has the sha256 given in the go-ahead; every line of it
(sha256, size, repository-relative path, source) matches the file at `STAGE/place/<path>`; the tree `STAGE/place`
holds exactly those files; the staged `README.md` and the report equal `IN4/texts_v2/evidence_README.md` and your
`A/pfc_main_v7.md`; the staged copies of YOUR files equal your originals in `A` (your logs as they stood at
Hand-back 3: a staged log that is a strict prefix of your log now is correct — say so); the inventory lists every
other evidence file with its sha256 and size. Any mismatch: STOP and hand back.

## Step 2 — the two placements (each alone in its command and message)
1. `cd /Users/liamwelsh/Claude/turmite-lean && cp -n STAGE/place/docs/m2_plateau_first_contact_report.md /Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_first_contact_report.md`
2. `cd /Users/liamwelsh/Claude/turmite-lean && cp -R -n STAGE/place/docs/m2_plateau_first_contact_evidence /Users/liamwelsh/Claude/turmite-lean/docs/`
(with `STAGE` written out in full). Before the first, check that neither destination exists. Log a clock reading
after each.

## Step 3 — verify the placed tree
With a script of yours (reading only): every manifest line matches the placed file (sha256, size, regular file,
mode 644; directories 755); the evidence folder holds exactly the manifest's evidence files; no file with a Lean or
build suffix; the end-strip report still has sha256 `94211fa4f8e688d87bb2a156fa6ce7e21d4acc47c4c48734314bd7a7ee1cbb1f`
and the verbatim record sha256 `6b868dde7af945dd0e9d90b2dc395bb156619bd8aa3d6ea122232239773883b4`; `git status
--porcelain` (unfiltered) shows the author's 17 untracked entries, the modified end-strip report and three new
untracked entries (the verbatim record, the report, the evidence folder) and nothing else; nothing is staged. Any
mismatch: STOP and hand back; do not stage.

## Step 4 — the one add and the one commit (each alone in its command and message)
1. `cd /Users/liamwelsh/Claude/turmite-lean && git -C /Users/liamwelsh/Claude/turmite-lean add --pathspec-from-file=PATHS`
   (`PATHS` = my path list, written out in full; its sha256 is in the go-ahead). Then, in a separate read-only
   command, check the index: `git diff --cached --name-status` must show exactly the paths of my list, one `M`
   (`docs/m2_plateau_end_strip_report.md`) and the rest `A`; nothing else staged. A mismatch: STOP and hand back
   without committing (leave the index as it is and say so).
2. `cd /Users/liamwelsh/Claude/turmite-lean && git -C /Users/liamwelsh/Claude/turmite-lean commit -F MSG`
   (`MSG` = `IN4/texts_v2/commit_message.txt`, written out in full). No other option: no `--amend`, no `-a`, no
   `--no-verify`, no tag, no push.
Then, read-only: the commit's hash, parent, branch and `git status --porcelain` (expect the author's 17 entries only).

## Hand-back 4 (concise)
First line `PHASE 4 COMPLETE: placed and committed <full hash>` or `STOPPED: …`. Then: your step-0 findings; the
results of steps 1 and 3; the clock readings of the two placements, the add and the commit; the commit's parent and
the number of its paths by status letter; the final porcelain count; breaches, failures, refusals and harness
displays with clock readings; what you did NOT do (no push, no tag, no amend, nothing else changed).
