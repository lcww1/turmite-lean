# Brief — M2: independent kernel inventory and the case-mode fallback: Phase 6 (the report's fourth version; your second reading of my texts; PLACEMENT; inventory; path list)

Phase 5 is accepted. This brief continues the earlier ones: their paths, rules and the commission stay in force, with
the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays
READ-ONLY in this phase. The commit is a later, separate go-ahead; it will be yours to make, by ONE `git add` of an
explicit path list and ONE `git commit`. No Lean, Lake or verifier run.

## What my review of Phase 5 found
1. My script audits (from a copy of your record made at 19:37:46 GMT on 2026-11-29): 53 tool calls (26 Bash, 4 Edit,
   10 Read, 12 Write, the hand-back), every message with exactly one tool call; no error-flagged result; no git
   write; no second `cd`; no repository-changing command; nothing written outside `A`; no compaction record. My
   state check is identical to the one after Phase 3 apart from its time line (21 entries; nothing staged; 7,681 of
   the 7,682 baseline hashes; the 7,001 archive files and the author's 1,514 files unchanged).
2. The report's third version: I read every changed line. S-1 to S-8 are applied. Two of the shortenings made a
   sentence less exact: `IN6/session_review_of_main_text_v3.txt`, findings T-1 and T-2 (WORDING). They make the
   FOURTH version, which is the final one (step 1). The limit was mine and again too tight (item 14 of
   `IN6/my_failures.txt`).
3. Your reading of my two texts (33 findings): every finding is adopted or answered, none rejected:
   `IN6/session_decisions_on_first_reading.txt`. Before adopting a proposed wording I checked its facts where I
   could. The SECOND versions are `IN6/texts/evidence_README.md` (206 lines) and `IN6/texts/commit_message.txt` (122
   lines); `IN6/changes_v1_to_v2.txt` holds the two unified diffs. My own re-reading of the whole second versions
   changed three more passages (the end of the decisions file lists them): "on each version" said more than was
   done (the second faulty producer, E16, N6 and N7 ran for the final versions only).
4. P1-33 (the attribution line): the three closing lines stay verbatim; I shall put your observation to the author in
   my hand-back.
5. Your final map `A/last_map.tsv` and your pending list `A/last_map_pending_final.txt` are accepted.
6. My failure list is `IN6/my_failures.txt` (items 11 to 14 are new; it is my LAST list before the commit).

## New paths
- `IN6` = `SP/iif_inputs_phase6` (read-only): this brief; `session_review_of_main_text_v3.txt`;
  `session_decisions_on_first_reading.txt`; `my_failures.txt`; `changes_v1_to_v2.txt`; `texts/evidence_README.md`
  and `texts/commit_message.txt` (the SECOND versions).
- `ST` = `SP/iif_stage_1` (read-only; it exists when you read this): my staging tree. `ST/place/` holds, at
  repository-relative paths, my files of the evidence folder (`README.md`, `orchestrator_checks/`, `process/` with
  `process/briefs/` and `process/session_text_versions/`). `ST/MANIFEST.txt` lists each with sha256, size, path and
  source; its own sha256 is in the message that sent you here. Change nothing under `ST`, not a mode either.
- `EV` = `REPO/docs/m2_independent_inventory_case_mode_fallback_evidence` (fourteen files now).
- `RPT` = `REPO/docs/m2_independent_inventory_case_mode_fallback_report.md` (it does not exist yet).

## Rule changes for Phase 6
- You CREATE files in the repository only as this brief says. Each command that writes into `REPO` is ALONE in its
  command apart from the leading `cd`, is the only tool call of its message, and names every path in absolute form.
  Nothing existing is overwritten (`cp -n`; `install -m 644` to a path that does not exist); if a destination
  exists, STOP and tell me. You change no other file: the placed verifier and driver, the fourteen outputs of the
  run and the commission's record stay as they are.
- ONE tool call per message, in every message. Nothing in `A` is edited in place once frozen, moved or deleted. No
  polling, no background run.
- After a compaction: log it, re-read the rules, and before you write who observed or decided something, check it
  against your logs.
- What you log after you take the snapshots of your logs for the placement does not enter the commit; I report it to
  the author in my hand-back, from your hand-back and your logs.

## Step 0 — preflight
`date -u`; HEAD; branch; the status of rule 4 (expected: the 21 lines of your last state); nothing staged;
`shasum -a 256` of this brief, of the two texts and of `ST/MANIFEST.txt` (compare them with the values in my message;
if one differs, STOP).

## Step 1 — the report's fourth version (scratch)
`A/main_text_v4.md`: the third version with T-1 and T-2 applied in my words (if you find a word of mine wrong, say
so and stop). At most 2,520 words by your counting script, the Summary at most 140; the count of record, the diff
against the third version and the sha256 kept; frozen before step 2. It is the FINAL version: the report file of your
tree.

## Step 2 — your SECOND adversarial reading of my two texts (scratch; BEFORE any placement)
Read the second versions, each IN FULL, not only the changed passages: a changed sentence can be wrong in a new way,
and my additions of point 3 were not in your first reading. The lens of the first reading applies again (the wrong
party; a count, a time or a name without an output; a claim of completeness that is not true — read the verifier's
stage lines and your subcommands again before you agree with "every", "each", "only", "never"; a file or folder
named and absent, or present and described wrongly, or a kind of file present and not covered; the commit message
saying more than was done or other than the report's fourth version). In addition:
(a) each of your 33 findings: is it answered in the texts as `IN6/session_decisions_on_first_reading.txt` says;
(b) by your script (output kept): every file and folder that the README names between backticks, against
    `ST/MANIFEST.txt`, your final map of step 5, your pending list and the fourteen files of `EV` — each must be
    found in one of them, or be named by you as a finding; and every FOLDER of the two trees covered by a sentence
    of the README;
(c) every number in both texts against an output that you name.
Write `A/review_of_session_texts_pass2.txt`: findings P2-1, ... each MATERIAL or WORDING, with the text, what is
wrong and a proposed replacement; if there is none, the words NO FINDING for that text.
ANY finding of either class: STOP here, place nothing, hand back — I decide before anything of my texts is placed.
(A clause that becomes true only by an act of this phase or by the commit is not a finding if the act is planned in
this brief; list such clauses.)

## Step 3 — check my staging tree against its manifest (a script of yours, read-only)
Every file under `ST/place` has the sha256 and the size of its manifest line; the manifest lists exactly those
files; every path begins `docs/m2_independent_inventory_case_mode_fallback_evidence/`; no file ends in `.lean`,
`.olean`, `.ilean` or `.ndjson`; no link; every file has mode 644 and every directory 755; no destination exists in
`REPO` yet; no path of mine equals a path of your tree; the staged `README.md` and `process/commit_message.txt`
equal the two files of `IN6/texts/` byte for byte. If anything fails: STOP.

## Step 4 — placement of my tree (ONE command, alone, full paths written out)
`cp -R -n ST/place/docs/m2_independent_inventory_case_mode_fallback_evidence/. REPO/docs/m2_independent_inventory_case_mode_fallback_evidence/`
Then, read-only: every manifest file is in place with its sha256, size and mode 644; the fourteen outputs of the run
are unchanged; `EV` holds exactly the fourteen and the manifest's files.

## Step 5 — your files, through a staging tree of your own (TWO placement commands)
Build `A/last_stage/place/docs/...` (files copied from `A`, mode 644, directories 755; nothing in `A` changed) with
a manifest `A/last_stage/MANIFEST.txt` (sha256, size, repository-relative path, source) and a NEW final map
`A/last_map_final.tsv` (`<repository-relative path><TAB><source path relative to SP>`; the earlier maps stay as
they are); a file that you generate for the tree is first written to a path in `A` outside the tree, and that path
is its source. The tree holds:
- `docs/m2_independent_inventory_case_mode_fallback_report.md` — `A/main_text_v4.md`, byte for byte;
- under `EV`: everything of your map `A/last_map.tsv` (the report row excepted, which is the line above), with what
  was pending: the fourth version of the report with its count, diff and check under `process/text_versions/`; your
  logs of Phases 5 and 6 as snapshots taken when you build the tree (your logs go on afterwards, which is
  expected); `process/failures_and_reruns.txt`, generated by your script from the logs and snapshots, with that
  script; the state captures and hand-backs up to the snapshot; `process/review_of_session_texts_pass2.txt` with the
  script and output of its checks; the final map with its check script and output.
  The names that my README gives for your files must be the names in your tree: check them by script against the
  README's text.
Check the tree by script (every file against its manifest line and its source; modes; no forbidden suffix; no link;
no destination exists in `REPO`; no path outside the report file and `EV`; no path that my manifest also holds; none
of the fourteen outputs; not `process/inventory.txt`). Then the two commands, each alone:
1. `cp -n A/last_stage/place/docs/m2_independent_inventory_case_mode_fallback_report.md REPO/docs/m2_independent_inventory_case_mode_fallback_report.md`
2. `cp -R -n A/last_stage/place/docs/m2_independent_inventory_case_mode_fallback_evidence/. REPO/docs/m2_independent_inventory_case_mode_fallback_evidence/`
and, read-only, every file of your manifest in place with its sha256, size and mode 644.

## Step 6 — LAST: the inventory (one placement command)
Generate `A/inventory.txt` by a script: one line per file of `EV` (the inventory itself excepted),
`<sha256>  <size in bytes>  <path relative to EV>`, sorted by path (plain byte order). Place it by ONE
`install -m 644` as `EV/process/inventory.txt` (alone), and check it against the files once written. (Its generator
stays in `A`; it is not placed.)

## Step 7 — the path list (scratch only)
`A/paths_to_stage.txt`: the paths that the commit will hold, one per line, sorted: the one modified tracked file
(`scripts/verify_parity.sh`) and every untracked file that is not the author's (the author's are `backups/` and
`docs/postrelease_*`), taken from `git -C ... ls-files --others --exclude-standard` and `git -C ... diff --name-only`.
Report its count by top directory; `scripts/plateau_terminal_sliding/KernelReference.lean` and the commission's
record must be in it. Do NOT run `git add`.

## Step 8 — state check and hand-back
The status of rule 4; nothing staged; `EV`: number of files, no forbidden suffix, no link, no executable bit.
Hand-back 6 (concise): first line `PHASE 6 COMPLETE: files placed; inventory written; nothing staged` or
`STOPPED: ...`; then the fourth version of the report (sha256, words); the second reading (each of P1-1 to P1-33
answered / not; findings, if any; the clauses that become true later); the manifest check of my tree; the
placements with their clock readings (three `cp` commands and one `install`); your tree (number of files by folder;
manifest sha256); the inventory (lines, sha256); the path list (count, by top directory, its sha256); every failure,
rerun, breach and harness display with its clock reading — count your messages with more than one tool call, your
commands with a relative repository path and your commands with a second `cd` before you write "none"; what you did
not do. Do NOT run `git add` or `git commit`.
