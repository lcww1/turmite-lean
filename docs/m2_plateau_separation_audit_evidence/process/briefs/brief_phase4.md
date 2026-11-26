# Brief for Phase 4 (M2 plateau separation audit) — from the orchestrating session

Phase 3 is accepted. `OPEN/brief_psa.md` stays in force (paths, rules 1–14), with the rule changes below. New
read-only folder `IN4` = `SP/psa_inputs_phase4`: this file; `texts_v2/` (the second versions of my four texts);
`changes.txt` (my note on each of your findings, then every change from the first versions as a unified diff per
text); `place/` (the staging tree: the new files at their repository-relative paths) and `MANIFEST.txt` (sha256,
size, repository path and source of every file of `place/`).

## What my review of Phase 3 found
1. Conduct: my script audit of your transcript since the brief (counts and shortened command heads only): 16 tool
   calls (9 Bash, 4 Read, 2 Write, 1 hand-back); no message with more than one call, no error-flagged result, no
   second `cd`, no Lean or Lake run, no network, no git mutation, no write outside your scratch. The repository is
   unchanged (my script, 01:07:15).
2. Your findings file (`A/review_of_session_texts_pass1_v2.txt`, sha256 `66113612…4b77`): read in full. All eight
   MATERIAL findings are accepted and applied. All WORDING findings are applied except 22: the Attribution line
   stays as the author's standing formula, and I put your finding to the author in my hand-back. On 21: my list is
   completed; your later steps stay in the past tense because the message is read only once the commit exists — if
   a step does not happen as planned, the message is rewritten before the commit.
3. One discrepancy, in your Hand-back 3 and not in the file: it says "Three of T1's MATERIAL findings and four of
   its WORDING ones are in my own text"; the file marks two material ones (3, 4) and three wording ones (7, 8, 9)
   as your own text. The completion record follows the file. Say in Hand-back 4 which is right.
4. Finding 17, resolved from my session record: my command of 00:23:28 displayed ComponentToggle.lean 225–244,
   Companions.lean 112–119 and AdmissibleChange.lean 170–196 — seven statements, `stageRecord_changedField` among
   them; my clock entry 4 named only six. After your reading I also read `gammaCell_iff`, `K2_iff` and the
   definitions `lapVisited`, `lapIter`, `visitedIter`, `PiDomain` and `K2` (Lap.lean 84–92, Transport.lean 55–66,
   Companions.lean 40–48, DecisionDomains.lean 52–72 and 136–160). The report's section 8 and the completion record
   now say this.
5. Changes of mine BEYOND your proposals (all are in `changes.txt`; read them as adversarially as the rest):
   - T1 header: the detail of what I checked, read and changed is moved into section 8; the header points there;
   - T1 section 8: restructured — Reproduced now (by party) / Read, not reproduced / Relied on, neither reproduced
     nor re-read / Neither read nor reproduced / The session's changes to the subagent's draft;
   - T1 section 5 (your finding 7): a tagged quotation of `K2_iff` (DecisionDomains.lean:72) instead of a bare
     line reference;
   - T1 appendix, last paragraph: "The note's set contains K2_i" became "The note's set is K2_i (`K2_iff`)";
   - T2: two rows of the course table for Phase 3; a paragraph on your first reading and what I did with it; my
     unflagged traceback of 00:50:30; the "00:4x" of my clock log's entry 6;
   - T3: `process/first_versions/` (my four texts as you first read them, so that the line numbers of your first
     findings can be followed) and the names of your findings files;
   - T4: my own steps listed in full.
6. The evidence plan changed accordingly: 47 staged files (the four first versions are new in it) and nine files
   that you add last (both versions of your first findings file are kept, under their own names).

## Rule changes for Phase 4
- Rule 10 becomes: you may CREATE the new files that this brief names — `docs/m2_plateau_separation_audit_report.md`
  and files under `docs/m2_plateau_separation_audit_evidence/` — and nothing else. You modify, move, rename or delete
  NO existing file (the two appended reports and the verbatim record included), and you run no `chmod`, `mv` or `rm`
  on anything in the repository. No `git add`, no commit, no other git mutation in this phase.
- Every command that writes into the repository is ALONE in its command apart from the leading `cd`. Each is a
  `cp -n` (never an overwrite), except the one inventory command of step 5.
- If a check of steps 2 to 6 fails: STOP, change nothing further, hand back.

## Step 1 — your SECOND adversarial pass (scratch)
Check `IN4/texts_v2/*` against `IN4/changes.txt`: (i) that each accepted finding is applied as I say; (ii) every
new or changed sentence under the heads (a)–(f) of the Phase 3 brief — above all every statement about you and
every statement of the mathematics; (iii) your citation script on the report (output
`A/cite_check_main_final2_out.txt`); (iv) the README and the completion record against `MANIFEST.txt` and the list
of your last files in step 4. Write `A/review_of_session_texts_pass2.txt` in the form of the first (MATERIAL or
WORDING; what you checked; what you could not check).
If there is ANY MATERIAL finding: STOP after writing the file and hand back; place nothing. WORDING findings do not
stop you: they are recorded in your file and reported.

## Step 2 — verify the staging tree (read-only; output `A/staging_check_out.txt`)
With a script of yours: every file under `IN4/place` is in `MANIFEST.txt` with that sha256 and size, and nothing
else is there (47 files); every file has mode 644, none is a link, none ends in `.lean`, `.olean`, `.ilean` or
`.ndjson`; the four texts in the tree are byte-identical to `IN4/texts_v2/` (the report →
`docs/m2_plateau_separation_audit_report.md`; `completion_record.md` and `commit_message.txt` → `…/process/`;
`evidence_README.md` → `…/README.md`); every file whose source the manifest gives as `SP/psa/…` is byte-identical
to your original in `A`; `REPO/docs/m2_plateau_separation_audit_report.md` and
`REPO/docs/m2_plateau_separation_audit_evidence` do not exist yet.

## Step 3 — placement: two commands, each alone (full absolute paths)
1. `cp -n IN4/place/docs/m2_plateau_separation_audit_report.md REPO/docs/m2_plateau_separation_audit_report.md`
2. `cp -R -n IN4/place/docs/m2_plateau_separation_audit_evidence REPO/docs/` — the source WITHOUT a trailing
   slash; the destination is the existing `docs` directory.
Then, read-only: the 47 placed files have the manifest's sha256 and size and mode 644, the new directories mode
755 (output `A/placement_check_out.txt`).

## Step 4 — your last files: each by ONE `cp -n`, alone, in this order
Into `REPO/docs/m2_plateau_separation_audit_evidence/`:
1. `citation_checks/subagent_report_out.txt` ← `A/cite_check_main_final2_out.txt`
2. `process/review_of_session_texts_pass1.txt` ← `A/review_of_session_texts_pass1.txt` (the superseded first
   version, unchanged)
3. `process/review_of_session_texts_pass1_v2.txt` ← `A/review_of_session_texts_pass1_v2.txt`
4. `process/review_of_session_texts_pass2.txt` ← `A/review_of_session_texts_pass2.txt`
5. `process/failures_and_reruns.txt` ← a file that you write now in `A`: failures, reruns and breaches BY PARTY for
   the whole milestone up to that moment.
   - For the orchestrating session, these are the facts (mine to state; mark them "as stated by the session"):
     (S1) one error-flagged command, stamped 26 Nov 00:47:20 in its session record — a scratch command of several
     lines in which its own edit script refused an edit block that did not match the README's wording, after which
     two further lines failed for a file and a folder not yet written; it wrote one scratch edit file and nothing
     else, and was redone in separate commands; (S2) one unflagged failure, stamped 00:50:30 — a probe of one of
     its own tools without arguments printed a traceback and wrote nothing; (S3) its clock log's entry 6 has
     "00:4x" where no time had been displayed (corrected in entry 7), and its entry 4 named six of the seven lemma
     statements that its command of 00:23:28 had displayed (corrected in entry 8 and in the completion record);
     (S4) its note, written before the brief, had the witness's lap only at k ≥ i + 2, asked whether its
     "CONSECUTIVE odd returns never have equal data" was already a reviewed statement (it is the earlier K10), and
     had neither the parity of a run's ends nor Theorem E; (S5) the faults that your two readings found in its
     texts — from your own files; of the first reading's 8 material and 14 wording findings, 6 and 11 are in the
     session's own writing, and all were applied except finding 22; (S6) its context was compacted once, at
     00:40:14 on 26 November, and it re-ran its transcript audits, state check and citation checks afterwards;
     (S7) no command of the session was refused by the harness, and it ran no Lean, Lake, verifier or nanoda
     process.
   - For yourself: B1, B2, F1, the superseded first version of the pass, the gap that you found in the
     reconciliation, the superseded first version of your first findings (three wrong line references), the count
     in your Hand-back 3 if it was wrong, and whatever this phase adds.
   - For the harness: refusals (none so far for either party) and the displays H1 to H4 and any later one.
6. `process/subagent_clock.txt` ← `A/clock.txt`; 7. `process/subagent_conduct.txt` ← `A/conduct.txt`;
   8. `process/subagent_failures.txt` ← `A/failures.txt` — your three logs as they stand at that moment (make your
   log entries for steps 1 to 5 first; the logs go on after the copy, and what they add is reported in your
   hand-backs).

## Step 5 — the inventory: LAST, alone in its command
`python3 -I /Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_reduction_evidence/process/make_inventory.py /Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_separation_audit_evidence /Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_separation_audit_evidence/evidence_inventory.txt`
It is the previous milestone's tracked script, used unchanged: it reads the evidence folder, refuses an existing
output and writes that one file. Expected: 54 lines (46 staged evidence files and your 8), the evidence folder then
holding 55 files.

## Step 6 — state check and path list (read-only), then STOP
- `git status --porcelain`, unfiltered: 22 entries expected — the author's 17, two ` M`, three `??` (the verbatim
  record, the report, the evidence folder); nothing staged; HEAD still `f0f5a9ca…`.
- The evidence folder: 55 files, each mode 644, no link, no forbidden suffix; every inventory line matches its file.
- `A/paths_to_stage.txt`: the two modified reports and every untracked file that is not the author's (not under
  `backups/`, not `docs/postrelease_*`), one repository-relative path per line, sorted with `LC_ALL=C`: 59 lines
  expected (2 modified, the verbatim record, the report, 55 evidence files).
- STOP. No `git add`.

## Hand-back 4 (concise)
First line `PHASE 4 COMPLETE: second reading written; 47 + 9 files placed; nothing staged` or `STOPPED: …`. Then:
the second pass's findings (MATERIAL in full; WORDING one line each) with the file's path, lines, bytes and sha256;
the results of steps 2 to 6 with their counts; the sha256 of the inventory and of `A/paths_to_stage.txt` with its
line count; the clock reading of each repository-writing command; failures, breaches and harness displays; whether
your context was compacted; what you did NOT do.
