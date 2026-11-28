# Brief — M2: audit names, guard identity, anchor E: Phase 4 (third version of this milestone's report; your SECOND reading of my two texts; second version of your failure-list generator; NOTHING is placed)

Phase 3 is accepted. This brief continues the earlier ones: their paths, rules and the commission stay in force,
with the changes below. Nothing here authorises a placement, a staging, a commit, a push, a tag or any network use.
Git stays READ-ONLY. No Lean, Lake or verifier run. The repository is not written at all in this phase: everything
you write goes to `A`.

## What my review of Phase 3 found
1. My script audits (from a copy of your record made at 19:12:27 GMT on 2026-11-28): 33 tool calls (20 Bash, 7
   Write, 4 Read, 1 Edit, the hand-back); every message with exactly one tool call; ONE error-flagged result
   (19:10:12, the command that failed on shell quoting, as you reported); no git write; no second `cd`; exactly ONE
   repository-writing command, alone (19:03:09, the `cp` of the edited report). My own checks: the placed report is
   byte-identical to the result I had computed (sha256 `f446b293…7a3c`; lines 129, 137, 139; numstat `3 3`; my
   citation check: 70 tagged quotations, 0 failures); status 21 entries, nothing staged; 7,112 of the 7,114 baseline
   hashes hold (the verifier and the previous report differ); the 6,437 archive files and the author's 1,514 files
   are unchanged.
2. Your second version of this milestone's report (sha256 `9e9cffec…2cfa`): read by me in full. S-1 to S-6 are
   applied; what you left out of S-2 and S-3 is accepted as you wrote it. My reading is
   `IN4/session_review_of_main_text_v2.txt`: three WORDING findings (S2-1, S2-2, S2-3), no MATERIAL one.
3. Your first reading of my two texts: all eleven findings are adopted (`IN4/session_decisions_on_pass1.txt`); P1-12
   goes to the author and the attribution line stays verbatim. The SECOND versions are `IN4/texts/`; the diff is
   `IN4/changes_v1_to_v2.txt`. They also carry changes of my own that your reading did not ask for (my failures 6
   and 7 in `IN4/my_failures.txt`): one paragraph of the commit message re-wrapped; my two repository writes (the
   creation of the branch; the placement of the commission's record) and your later acts (the placement of the
   evidence files; the commit) named in both texts; the README's sentence "Read-only checks by both parties."
   replaced by the writes into the repository, by party.
4. On P1-5 I take the second way: a second version of your generator (step 3).

## New paths
- `IN4` = `SP/nfa_inputs_phase4` (read-only): this brief; `texts/evidence_README.md` and `texts/commit_message.txt`
  (the SECOND versions of my two texts); `changes_v1_to_v2.txt`; `session_decisions_on_pass1.txt`;
  `session_review_of_main_text_v2.txt`; `my_failures.txt` (items 0 to 8; it replaces the earlier lists);
  `orchestrator_clock_snapshot.txt` (my clock up to its entry 5: the source for what I say about my own acts).

## Rule changes for Phase 4
- NO command of this phase writes into `REPO`. ONE tool call per message, in every message. Nothing in `A` is edited
  in place once frozen, moved or deleted. No polling: if you start anything in the background, wait for its notice.

## Steps
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (the 21 lines of your last state); nothing
   staged.
1. `A/main_text_v3.md`: the third version of this milestone's report = the second with my findings S2-1 and S2-2
   answered (S2-3 if it costs nothing). If you disagree with one, say so and leave the passage. Nothing else
   changes: sections 1 to 5 keep their sentences and figures. Limits as before: at most 2,000 words by your counting
   script, Summary at most 140. Keep `A/changes_main_v2_to_v3.txt`, the check output and the hash; frozen when you
   hand back. THIS is meant to be the report's final text.
2. YOUR SECOND READING of my two texts (scratch): every changed passage of `IN4/changes_v1_to_v2.txt`, read in the
   second versions against your logs, the files in `A`, the repository state (read-only), the commission, my clock
   snapshot and the placement plan. Say for each of P1-1 to P1-11 whether it is answered. Read my own additions as
   adversarially as the rest: is each clause about MY acts supported by my clock snapshot and by what you can see
   in the repository (the branch; the untracked record file); is each clause about YOUR acts true, or true once the
   placement and the commit have been made as planned (if a clause can only become true later, say which act makes
   it true); does any sentence still read as a statement of everything a party did, or of nothing else having
   happened, without a source that shows it. Then read the README's paragraph "What was run here, and what is
   earlier evidence" and the commit message's paragraphs "What was run" and "Who wrote what" once more as wholes.
   Write `A/review_of_session_texts_pass2.txt`: findings P2-1, … each MATERIAL or WORDING, each with the text, what
   is wrong and a proposed replacement; counts per text; if there is none, say so. Nothing of my texts is placed in
   this phase, whatever you find: I decide on every finding of either class before my staging tree is built.
3. SECOND VERSION OF YOUR GENERATOR (scratch): `A/failures_and_reruns_gen_v2.py` = the first version plus one
   argument, the path of the session's list; it writes your part from your logs exactly as before and then, under a
   heading that marks it as stated by the session, the bytes of that file unchanged. The first version stays as it
   is (both versions will be placed, in `process/`). Test it with `IN4/my_failures.txt` into
   `A/failures_and_reruns_test.txt` (a test output; the file of record is generated at the placement, from the log
   snapshots and from my LAST list) and check by script that the session's part equals the input byte for byte.
4. State check and hand-back: `date -u`; HEAD; the status of rule 4; nothing staged.

## What comes after this phase (for your reading of the plan in step 2; do NOT do any of it now)
A placement phase, on a separate brief: my staging tree (my `README.md`, `orchestrator_checks/`, my files of
`process/` with `process/briefs/` and `process/session_text_versions/`) placed by ONE `cp -R -n` of yours; your
staging tree (the report file and your files of the evidence folder per your final map, with what is pending)
placed by TWO commands; the inventory last, by one `install -m 644`; the path list in scratch. Then, on a further
brief, the commit: ONE `git add --pathspec-from-file` and ONE `git commit -F`, both yours.

## Hand-back 4 (concise)
First line `PHASE 4 COMPLETE: third version of the milestone text; second reading done; generator v2; nothing placed`
or `STOPPED: …`. Then: the third version (sha256, words; each of S2-1 to S2-3 applied / not, and why); the second
reading (counts per text; each of P1-1 to P1-11 answered / not; each new finding in one line with its class); the
generator (the test's result); every failure, rerun, breach and harness display with its clock reading — count your
messages with more than one tool call, your commands with a relative repository path and your commands with a
second `cd` before you write "none"; what you did not do.
