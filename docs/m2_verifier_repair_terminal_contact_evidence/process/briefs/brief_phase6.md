# Brief — M2 verifier repairs and terminal companion contact: Phase 6 (third version of the report; second reading; PLACEMENT; inventory; path list)

Phase 5 is accepted. This brief continues the earlier ones: their paths, rules and the commission stay in force,
with the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays
READ-ONLY in this phase. The commit is a later, separate go-ahead; it will be yours to make, by ONE `git add` of an
explicit path list and ONE `git commit`. No Lean, Lake or verifier run.

## What my review of Phase 5 found
1. My script audits (from a copy of your record made at 16:04:31 GMT on 2026-11-28): 27 tool calls (14 Bash, 7 Read,
   5 Write, the hand-back); every message with exactly one tool call; ONE error-flagged result (16:02:14, the inline
   check that you reported); no git write; no second `cd`; nothing written outside `A`; one command that my pattern
   counts as naming a repository path in relative form (16:02:26: it is the text of your own log entry, not a path
   used). State check identical to the one after Phase 2.
2. The second version of the report (sha256 `1f4043e2…e66e`): its changed lines read by me; my own citation check:
   67 tagged quotations, 0 failures. R-1 to R-12 are applied. Accepted, with the three replacements of step 1.
3. Your first reading of my two texts: all 18 findings applied in the second versions (`IN6/texts/`; the diff is
   `IN6/changes_v1_to_v2.txt`); P1-19 goes to the author, the attribution line is unchanged. On P1-6: your command
   ended `> …/production_run_output.txt 2>&1` (my audit of the submitted command), so "standard output and error"
   stays, with that reason. On P1-11: "after each phase up to the placement".
4. My decisions on your seven points about the plan:
   (1) yes: write versions of the two regression READMEs adapted to the evidence layout and place THOSE as
       `regression/README_regression.md` and `regression/phase1/README_regression.md`; the versions written beside
       the runs go to `process/subagent/` as `README_regression_phase2_as_run.md` and
       `README_regression_phase1_as_run.md`;
   (2) noted: no output of the Phase 3 searches exists; the README says so;
   (3) the observation log's name is right;
   (4) place `audit_v2.exit_status.txt` as `regression/private_audit_controls_exit_status.txt`;
   (5) and (6) as you mapped;
   (7) the 17 top-level names of the author's untracked entries may stand in the state captures, and the one
       stand-in name in the guard controls: by my search (`git grep -l` for that name) two tracked files of earlier
       evidence folders already contain it. What stays out of the repository is the list of the 1,514 PATHS beneath
       those entries (my item 10). The author is told.
5. The report is placed from YOUR tree (it is your text and its final version is made in this phase); my tree holds
   only my files. This changes the plan of the Phase 5 brief (my failure 13).

## New paths
- `IN6` = `SP/vrc_inputs_phase6` (read-only): this brief; `texts/evidence_README.md` and `texts/commit_message.txt`
  (the SECOND versions of my two texts); `changes_v1_to_v2.txt`; `my_failures.txt` (14 items; it replaces the
  earlier lists; quote it as given).
- `ST` = `SP/vrc_stage_1` (read-only; it exists when you read this): my staging tree. `ST/place/` holds, at
  repository-relative paths, my files of the evidence folder (`README.md`, `orchestrator_checks/`, `process/` with
  `process/briefs/` and `process/session_text_versions/`). `ST/MANIFEST.txt` lists each with sha256, size, path and
  source. Change nothing under `ST`, not a mode either.
- `EV` = `REPO/docs/m2_verifier_repair_terminal_contact_evidence` (thirteen files now).

## Rule changes for Phase 6
- You CREATE files in the repository only as this brief says. Each command that writes into `REPO` is ALONE in its
  command apart from the leading `cd`, is the only tool call of its message, and names every path in absolute form.
  Nothing existing is overwritten (`cp -n`; `install -m 644` to a path that does not exist); if a destination
  exists, STOP and tell me. You change no other file: the verifier, the thirteen outputs and the commission's record
  stay as they are.
- ONE tool call per message, in every message. Nothing in `A` is edited in place, moved or deleted (a text under
  development may be rewritten until it is frozen; say when it is).

## Step 0 — preflight
HEAD, branch, the status of rule 4 (expected: the 20 lines of your last state), nothing staged. Clock line.

## Step 1 — the third version of the report: `A/main_text_v3.md` = the second version with exactly three replacements
(by a script; each must apply exactly once; they answer your own remark on P1-15 and my failure 14):
- Summary: `The paper audit is inconclusive: no case is excluded.` → `The paper audit is inconclusive: it derives no exclusion.`
- B8: `The contact adds no obstruction.` → `The audit derives no obstruction from the contact.`
- B8: `it excludes no family.` → `it derives no exclusion of any family.`
(If one of these strings is not in the second version exactly once, STOP and tell me what stands there.) Limits for
the third version: Summary 160, Part A 1,680, Part B 2,810, Part C 800, 5,460 in all. Word count, citation check,
`A/changes_main_v2_to_v3.txt`, the hash file; frozen at once. THIS is the report's final text.

## Step 2 — your second reading, limited to the changes (scratch; BEFORE any placement)
Every changed passage of `IN6/changes_v1_to_v2.txt` read in the second versions (`IN6/texts/`) against the sources,
as before; whether each of your findings P1-1 to P1-18 is answered; the README's description of `regression/`,
`process/`, `process/subagent/` and `process/report_versions/` read against what steps 4 and 5 of THIS brief will
place (will each clause be true once you have done them?); the commit message's paragraphs "What was run" and "Who
wrote what" once more as a whole. Write `A/review_of_session_texts_pass2.txt` (findings P2-1, …, each MATERIAL or
WORDING, with the counts; if there is none, say so). A MATERIAL finding: STOP here, place nothing, hand back.
WORDING findings are recorded and reported to the author; you go on.

## Step 3 — check my staging tree against its manifest (a script of yours, read-only)
Every file under `ST/place` has the sha256 and the size of its manifest line; the manifest lists exactly those
files; every path begins `docs/m2_verifier_repair_terminal_contact_evidence/`; no file ends in `.lean`, `.olean`,
`.ilean` or `.ndjson`; no link; every file has mode 644 and every directory 755; no destination exists in `REPO`
yet; the staged `README.md` and `process/commit_message.txt` equal the two files of `IN6/texts/` byte for byte. If
anything fails: STOP.

## Step 4 — placement of my tree (ONE command, alone, full paths written out)
`cp -R -n ST/place/docs/m2_verifier_repair_terminal_contact_evidence/. REPO/docs/m2_verifier_repair_terminal_contact_evidence/`
Then, read-only: every manifest file is in place with its sha256, size and mode 644; the thirteen outputs are
unchanged; `EV` holds exactly the thirteen and the manifest's files.

## Step 5 — your files, through a staging tree of your own (TWO placement commands)
Build `A/last_stage/place/docs/…` (files copied from `A`, mode 644, directories 755; nothing in `A` changed) with a
manifest `A/last_stage/MANIFEST.txt` (sha256, size, repository-relative path, source) and the final map
`A/last_map.tsv` (`<repository-relative path><TAB><source path relative to SP>`); a file that you generate for the
tree is first written to a path in `A` outside the tree, and that path is its source. The tree holds:
- `docs/m2_verifier_repair_terminal_contact_report.md` — `A/main_text_v3.md`, byte for byte;
- under `EV`: everything of your draft map, with the changes of point 4 above, and what was pending: the two adapted
  regression READMEs (check every path they name against the tree); `process/report_versions/` with the third
  version and its records; `process/review_of_session_texts_pass2.txt`; the later state captures;
  `process/failures_and_reruns.txt` and `process/make_failures_and_reruns.py` — generated by the script, BY PARTY:
  yours from your logs, all phases (every failure, rerun, deviation and breach, with its time; the compaction; what
  my audits found and you had not reported, if anything); mine from `IN6/my_failures.txt`, quoted as given and
  marked as stated by the session; and the counts of the readings in both directions by class;
  `process/subagent/clock.txt`, `conduct.txt`, `failures.txt`, `steps_log.txt` — snapshots taken when you build the
  tree (your logs go on afterwards; that is expected); `process/subagent/last_map.tsv` with its check script and
  output.
Check the tree by script (every file against its manifest line and its source; modes; no forbidden suffix; no link;
no destination exists in `REPO`; no path outside the report file and `EV`; no path that my manifest also holds).
Then the two commands, each alone:
1. `cp -n A/last_stage/place/docs/m2_verifier_repair_terminal_contact_report.md REPO/docs/m2_verifier_repair_terminal_contact_report.md`
2. `cp -R -n A/last_stage/place/docs/m2_verifier_repair_terminal_contact_evidence/. REPO/docs/m2_verifier_repair_terminal_contact_evidence/`
and, read-only, every file of your manifest in place with its sha256, size and mode 644.

## Step 6 — LAST: the inventory (one placement command)
Generate `A/evidence_inventory.txt` by a script: one line per file of `EV` (the inventory itself excepted),
`<sha256>  <size in bytes>  <path relative to EV>`, sorted by path (plain byte order). Place it by ONE
`install -m 644` as `EV/evidence_inventory.txt` (alone), and check it against the files once written. (Its
generator stays in `A`; it is not placed.)

## Step 7 — the path list (scratch only)
`A/paths_to_stage.txt`: the paths that the commit will hold, one per line, sorted: the one modified tracked file
(`scripts/verify_parity.sh`) and every untracked file that is not the author's (the author's are `backups/` and
`docs/postrelease_*`), taken from `git -C … ls-files --others --exclude-standard` and `git -C … diff --name-only`.
Report its count by top directory. Do NOT run `git add`.

## Step 8 — state check and hand-back
The status of rule 4; nothing staged; `EV`: number of files, no forbidden suffix, no link, no executable bit.
Hand-back 6 (concise): first line `PHASE 6 COMPLETE: files placed; inventory written; nothing staged` or
`STOPPED: …`; then the third version (sha256, words per part, citation check); the second reading (counts; each
finding in one line); the manifest check of my tree; the placements with their times (three `cp` commands and one
`install`); your tree (number of files by folder; manifest sha256); the inventory (lines, sha256); the path list
(count, by top directory); every failure, rerun, breach and harness display with its clock reading — count your
messages with more than one tool call, your commands with a relative repository path and your commands with a
second `cd` before you write "none"; what you did not do. Do NOT run `git add` or `git commit`.
