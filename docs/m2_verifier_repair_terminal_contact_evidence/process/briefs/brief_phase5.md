# Brief — M2 verifier repairs and terminal companion contact: Phase 5 (the report's second version; your reading of my two texts; your file map)

Phase 4 is accepted in its substance; the report needs a second version. This brief continues the earlier ones:
their paths, rules and the commission stay in force, with the changes below. Nothing here authorises a staging, a
commit, a push, a tag or any network use. Git stays READ-ONLY. THE REPOSITORY IS NOT CHANGED IN THIS PHASE (the
placement is the next phase). No Lean, Lake or verifier run.

YOUR CONTEXT WAS COMPACTED at the start of Phase 4 (your own log). Before anything else in this phase, re-read the
RULES of the first brief (`OPEN/brief_vrc.md`, the section "Rules") — in particular rule 2 (ONE tool call per
message: you sent three Edit calls in one message at 15:32:57) and rule 1 (no `cd` but the leading one, not in a
subshell either).

## What my review of Phase 4 found
1. My script audits (from a copy of your record made at 15:42:05 GMT on 2026-11-28): 75 tool calls (31 Bash, 21
   Read, 16 Edit, 6 Write, the hand-back); ONE message with more than one tool call (15:32:57, three Edit calls on
   your scratch text), as you reported; no error-flagged result; no git write; no relative repository path; no
   second `cd`; nothing written outside `A`. State check identical to the one after Phase 2. Your text: sha256
   `0d71189d…eca6`; my own citation check of it: 67 tagged quotations, 0 failures.
2. Your reading of my note: accepted. N-1 is my own item 6; N-2 to N-10 are right as wording points; the six
   verdicts are noted. I do not write a second version of the note: it stays frozen as evidence, with your reading
   beside it.
3. My reading of your text is `IN5/session_review_of_main_text_v1.txt`: 12 findings, 2 MATERIAL (R-1: the
   observation on the Parity stage's inventory is YOURS, of Phase 1, not mine — I have now confirmed it by reading
   line 9 of `scripts/parity/KernelAudit.lean` myself; R-2: the private-name pattern was written BEFORE the
   observation run and confirmed by it, by your own first hand-back) and 10 WORDING. No finding on Part B's
   mathematics.
4. My failure list has three more items (`IN5/my_failures.txt`, 11 items; it replaces the list of Phase 4).

## New paths
- `IN5` = `SP/vrc_inputs_phase5` (read-only): this brief; `session_review_of_main_text_v1.txt`; `my_failures.txt`;
  `texts/evidence_README.md` and `texts/commit_message.txt` (the FIRST versions of my two texts).

## Step 1 — the second version of the report: `A/main_text_v2.md` (scratch)
Apply R-1 to R-12 — each as you judge right; if you disagree with a finding, say so and leave the passage, with
your reason. Part C quotes my failures from `IN5/my_failures.txt` (11 items now). Limits for the second version:
at most 5,450 words in all; Summary 160; Part A 1,680; Part B 2,800; Part C 800. Change nothing else, except what a
changed passage forces (say what). Keep `A/changes_main_v1_to_v2.txt` (the diff of the two versions, and for each
change the finding it answers), the word count and `A/cite_check_main_v2_out.txt`. The first version stays as it is.
`A/main_text_v2.md` is frozen when you hand back.

## Step 2 — your adversarial reading of my two texts (scratch; they are NOT yet placed)
Read `IN5/texts/evidence_README.md` (it will be `README.md` of the evidence folder) and
`IN5/texts/commit_message.txt` (the message of the one commit) against your own logs, the files in `A`, the
repository state and the commission. They describe the evidence folder AS IT WILL BE after the next phase; the plan
is in "The placement plan" below — check the README against that plan and against what you actually have. Look for:
a sentence that credits the wrong party; a count, a time or a name that no output of yours or mine supports; a claim
of completeness ("every", "all", "only", "no … ran") that is not true; a file or folder that the README names and
that will not exist, or that will exist and is described wrongly; anything in the commit message that says more
than was done (in particular its paragraphs "What was run" and "Who wrote what"). Read the message's last three
lines as they are: the attribution line is the author's standing formula and stays verbatim; say, as a finding for
the author, whether it fits this commit. Write `A/review_of_session_texts_pass1.txt`: findings P1-1, … each MATERIAL
(stops the placement until changed) or WORDING, each with the text, what is wrong, and a proposed replacement; the
counts per text at the end.

## The placement plan (for step 2 and step 3; nothing is placed now)
`EV` = `docs/m2_verifier_repair_terminal_contact_evidence/` (it holds the thirteen outputs now).
- Placed from MY staging tree, through you, next phase: the report (your final text, byte for byte) as
  `docs/m2_verifier_repair_terminal_contact_report.md`; `EV/README.md`; `EV/orchestrator_checks/…`; my files of
  `EV/process/` (among them `process/briefs/`, `process/orchestrator_note_paper.md`, `process/commit_message.txt`).
- Placed from YOUR staging tree, next phase:
  - `EV/verify_parity_output.txt` (from `A/production_run_output.txt`), `EV/verifier_diff.txt` (from
    `A/verifier_diff_final.txt`), `EV/after_run_checks.py`, `EV/after_run_checks_output.txt`;
  - `EV/regression/`: from `A/regression_v2/` the three scripts, `README_regression.md`, the three logs of record,
    the results file of the guard run, the fixture states of the private-audit run (the five `.diff` files, under
    `regression/fixture_states/`), and the console captures if they add anything to the logs; from `A/regression/`
    into `EV/regression/phase1/`: its README, the two logs of record, the observation run's log, the results file of
    the guard run, and the two script versions as used (already named `….script_used.py.txt`). NOT the replicas, the
    shims, the isolated copies, the derived audits or anything else under `runs/` that is a working directory;
  - `EV/process/subagent/`: your four logs (snapshots), `spec_check.txt`, `make_repaired.py`,
    `verify_parity_repaired_v1.sh.txt` (your first version as inert text), `verifier_diff_v1.txt`,
    `review_of_v2_lines.txt` with your own diff of v1 against v2, the status and numstat captures,
    `paper_pass1.md` with its `.sha256`, its draft, `cite_check.py`, `p3_search.py` and their outputs,
    `review_of_session_note.txt` with the three search outputs, `word_count_main.py`;
  - `EV/process/report_versions/`: the versions of the report (`main_text_v1.md`, `main_text_v2.md`, …) with their
    hashes, word counts, citation-check outputs and the lists of changes;
  - `EV/process/`: your readings of my texts (`review_of_session_texts_pass1.txt`, …);
    `failures_and_reruns.txt` with its generator — the failures, reruns and breaches of BOTH parties, generated at
    the end from your logs and from my list as given.
- LAST: `EV/evidence_inventory.txt`, by your script.
No file may end in `.lean`, `.olean`, `.ilean` or `.ndjson`; every file mode 644, every directory 755. The folder
`process/report_versions/` carries the letters that the harness refuses in a name written by your Write tool: make
it by a script when the tree is built (next phase), as the previous milestone's evidence folder was made.

## Step 3 — your file map (scratch; no tree is built yet)
`A/last_map_draft.tsv`: one line per file that YOU will place, `<repository-relative destination><TAB><source path
relative to SP>`, for every file that exists now; and `A/last_map_pending.txt`: the files that will exist only in
the next phase (the final version of the report's records, your later readings, `failures_and_reruns.txt` and its
generator, the log snapshots). Check by script: every source exists, is a regular file and no link; no destination
twice; no forbidden suffix; no destination outside `EV`; total number of files and bytes. Report the largest five
files. If something of the plan above cannot be done as written (a file missing, a name that the harness refuses),
say so — do not improvise a different layout silently.

## Hand-back 5 (concise)
First line `PHASE 5 COMPLETE: second version of the report in scratch; first reading done; map drafted; nothing
placed` or `STOPPED: …`. Then: that you re-read the rules; the second version (path, sha256, lines, words in all
and per part, citation check; each finding R-1 to R-12 with applied / applied differently / not applied and why;
anything else that changed); the reading (counts per text; each finding in one line with its class); the map
(files, bytes, by destination folder; what is pending; anything of the plan that cannot be done); every failure,
rerun, breach and harness display with its clock reading — count your messages with more than one tool call, your
commands with a relative repository path and your commands with a second `cd` before you write "none"; what you did
not do.
