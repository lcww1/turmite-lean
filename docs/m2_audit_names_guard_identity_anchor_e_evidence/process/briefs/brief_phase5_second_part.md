# Brief — M2: audit names, guard identity, anchor E: Phase 5, second part (check of the README's fourth version; then the PLACEMENT as the Phase 5 brief describes it)

Your stop at step 1 was right, and it is what the brief asked for. This brief resumes Phase 5. The Phase 5 brief
(`IN5/brief_nfa_phase5.md`) stays in force for steps 2 to 7 and for the hand-back, with the path changes below;
its rules stay in force too. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git
stays READ-ONLY. The commit is a later, separate go-ahead. No Lean, Lake or verifier run.

## What my review of the first part found
1. My script audit (from a copy of your record made at 20:14:27 GMT on 2026-11-28): 15 tool calls (6 Bash, 6 Read,
   2 Write, the hand-back); every message with exactly one tool call; no error-flagged result; no git write; no
   command that writes into the repository. Nothing was placed: `EV` holds its thirteen files.
2. Your four findings are adopted in the FOURTH version of the README (`IN5B/texts/evidence_README.md`; the diff is
   `IN5B/changes_v3_to_v4.txt`; my decisions are the last part of `IN5B/session_decisions_on_readings.txt`):
   P3-1 as you proposed; P3-2 with a comparison of my own in place of the bare "copied unchanged" (my new check
   `orchestrator_checks/copied_scripts_check_output.txt` compares each of my scripts with the file of the same name
   in the previous milestone's evidence folder as committed at `6a1e91bf`: ten in `process/` are byte-identical);
   P3-3 in substance (after your stop, the first Phase 5 message is among the messages that my tree holds; the
   README now speaks of the message that RESUMED the placement, the one that brought you here); P3-4 as you
   proposed. The commit message is unchanged: its third version (`IN5B/texts/commit_message.txt`, byte-identical to
   `IN5/texts/commit_message.txt`) is final.
3. Your observation on my production-run check is right: the heading is corrected, the script prints for each
   tracked file of the window whether it differs from the baseline, and I ran it again (my failure 13).
4. Beyond your findings the fourth version brings the description of my own files up to date for this second part
   (the briefs of Phase 5 are two; three earlier versions of the README and two of the commit message; your check
   of the fourth version by name, `check_of_session_texts_v4.txt`; the new check among `orchestrator_checks/`).

## Paths for this part
- `IN5B` = `SP/nfa_inputs_phase5b` (read-only): this brief; `texts/evidence_README.md` (FOURTH version) and
  `texts/commit_message.txt` (third version, final); `changes_v3_to_v4.txt`; `session_decisions_on_readings.txt`;
  `my_failures.txt` (items 0 to 13: my LAST list before the commit; the generator's input; use it as given).
- `ST` = `SP/nfa_stage_2` (read-only; it exists when you read this): my staging tree for the placement, with
  `ST/MANIFEST.txt`. `SP/nfa_stage_1` is NOT placed and is not used again.
- Wherever the Phase 5 brief says `IN5/texts/`, `IN5/my_failures.txt` or `ST`, use the paths above.

## Steps
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (the 21 lines of your last state); nothing
   staged; `EV` holds 13 files; `RPT` does not exist.
1. YOUR CHECK OF THE FOURTH VERSION (scratch; BEFORE any placement): every changed passage of
   `IN5B/changes_v3_to_v4.txt`, read in the fourth version against `ST/MANIFEST.txt`, your plan and the files that
   the passages name (my new check output is in `ST/place/…/orchestrator_checks/`); say for each of P3-1 to P3-4
   whether it is answered; run your name check again on the fourth version. Write
   `A/check_of_session_texts_v4.txt` (findings P4-1, … each MATERIAL or WORDING; if there is none, say so). ANY
   finding of either class: STOP, place nothing, hand back. A clause that becomes true only by an act that this
   phase or the commit plans is not a finding: list such clauses.
2. to 7. As steps 2 to 7 of the Phase 5 brief, with the paths of this brief: the manifest check of `ST`
   (`SP/nfa_stage_2`; its `README.md` and `process/commit_message.txt` equal the two files of `IN5B/texts/` byte for
   byte); the placement of my tree by ONE `cp -R -n`, alone; your tree and its two placement commands, each alone
   (your tree also holds `process/check_of_session_texts_v4.txt`, and `process/failures_and_reruns.txt` is generated
   from `IN5B/my_failures.txt`); the inventory by ONE `install -m 644`, alone; the path list in scratch; the state
   check. The repository is written by exactly those four commands, every path absolute, nothing overwritten.

## Hand-back
As the Phase 5 brief's last section says (first line `PHASE 5 COMPLETE: files placed; inventory written; nothing
staged` or `STOPPED: …`), with the check of the fourth version in place of the check of the third. Do NOT run
`git add` or `git commit`.
