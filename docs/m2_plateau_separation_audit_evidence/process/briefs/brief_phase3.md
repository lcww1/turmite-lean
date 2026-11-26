# Brief for Phase 3 (M2 plateau separation audit) — from the orchestrating session

Phase 2 is accepted. `OPEN/brief_psa.md` stays in force (paths, rules 1–14), with this rule for Phase 3:
**you change NOTHING in the repository** (rule 10 as in Phase 1) — no placement, no staging, no commit; you write
under `A` only. New read-only folder `IN3` = `SP/psa_inputs_phase3`: this file; `texts/` (my four texts);
`support/` (what you need to check them).

## What my review of Phase 2 found
1. Conduct: my script audit of your transcript since the go-ahead (counts and shortened command heads only): 17
   tool calls (9 Bash, 3 Read, 4 Write, 1 hand-back); no message with more than one call, no error-flagged result,
   no second `cd`, no Lean or Lake run, no network, no git mutation; the two append runs each a single command
   (submitted 00:30:35 and 00:30:54). Nothing that you had not reported.
2. State (my script, 00:41:00): HEAD `f0f5a9ca…` on the branch; 20 porcelain entries (the author's 17, the two
   reports modified, the verbatim record); nothing staged; 6,032 of the 6,034 baseline tracked files unchanged and
   the other two are the appends, each with its earlier bytes as an exact prefix (68,728 and 31,658 bytes; 41 and 37
   lines added, none removed); the 5,389 archive files and the 1,514 untracked files unchanged.
3. Your reconciliation note: read and accepted, including the gap you located in §2.7 (i) of your frozen pass. Your
   report draft: my citation script finds 39 tagged quotations and no failure. I made three edits; the result is
   `IN3/texts/m2_plateau_separation_audit_report.md`:
   (i) the header's who-wrote-what sentence (it now says what I reviewed and what I edited);
   (ii) Summary item 1: "of every nonempty run (those of them that lie in the run)";
   (iii) a new section 8, "Checks reproduced in this milestone, and evidence merely read" (commission section 9:
   "Report checks actually reproduced separately from evidence merely read."); your "Not checked" is now section 9.

## Phase 3 — your adversarial reading of MY texts, first pass, in scratch only
The four texts in `IN3/texts/`:
- `m2_plateau_separation_audit_report.md` — the report's candidate (your draft with my three edits); it will be
  placed as `docs/m2_plateau_separation_audit_report.md`;
- `completion_record.md` — to be placed as `docs/m2_plateau_separation_audit_evidence/process/completion_record.md`;
- `evidence_README.md` — to be placed as `docs/m2_plateau_separation_audit_evidence/README.md`;
- `commit_message.txt` — the message of the one commit.

`IN3/support/`: `planned_evidence_tree.txt` (every file that I intend to place, with its source, and the files
that you will add last); `orchestrator_clock.txt` (my clock log as it stands); `orchestrator_transcript_audits.txt`
(my script audits of your transcript); `check_before_final_placement_output.txt` (my state check of 00:41:00); my
four citation-check outputs.

Read them as an adversary of the text, not as its co-author. For each text:
(a) every statement of fact — a number, a time, a hash, a file name, who did what, what a declaration says, what
    the commission says — against a source that you open: the repository's working tree, your own logs and files in
    `A`, `OPEN`, `IN2`, `IN3/support`. A statement about MY conduct that you cannot check from those is to be marked
    "not checkable by me" — neither accepted nor rejected;
(b) every statement of the mathematics against your frozen pass and your reconciliation: nothing stronger than the
    paper argument gives; nothing called proved, kernel-checked, new or excluded that is not; the principal target
    NOT proved; determination on R neither proved nor refuted; Theorem E a PAPER statement about the position of a
    collision in its run; no duration bound separates returns; a certified alternative is not an actual return;
(c) conduct sentences: no blanket claim; each party named for its own steps; "read" against "reproduced" for the
    Codex review exactly as the commission distinguishes them; nothing that says or suggests that Lean, Lake, the
    verifier or nanoda ran in this milestone; the two Claude parties not presented as independent reviewers of each
    other beyond what the blind protocol gives;
(d) form: the commit message is ASCII; its last three non-blank lines — the Attribution line and the two
    Co-Authored-By lines — are the author's standing formula and stay verbatim (if you think the Attribution line
    misdescribes the division of work, record that as a finding; propose no other trailer); people are "they" or
    are named by role, never "he" or "she"; no commit hash and no commit date of THIS milestone inside any text
    (the texts are part of the commit);
(e) the report against commission section 9: each item that it must contain; the main part concise with the
    derivations in the appendix; checks reproduced reported separately from evidence merely read;
(f) the README and the completion record against `planned_evidence_tree.txt`: every file that they name is in the
    plan under that name, and nothing is described that the plan does not contain.
Run your citation script on the report's candidate (output `A/cite_check_main_final_out.txt`).

Write `A/review_of_session_texts_pass1.txt`: numbered findings, each with the text, the line, the words quoted, why
they are wrong or unsupported, the source, and a proposed replacement. Class each MATERIAL (false; unsupported; a
failing quotation; a wrong number, time, hash or name; a claim beyond the commission or beyond the paper argument;
a wrong statement about a party) or WORDING. Add one short list of what you checked and found correct, and one of
what you could not check. Do not edit my texts and do not write corrected copies of them. Then STOP.

## Hand-back 3 (concise)
First line `PHASE 3 COMPLETE: first reading written; nothing placed, nothing staged` or `STOPPED: …`. Then: the
number of MATERIAL and of WORDING findings per text; every MATERIAL finding in full, with its proposed replacement;
the WORDING findings in one line each; path, lines, bytes and sha256 of the findings file; the result of your
citation check; failures, breaches and harness displays with clock readings; whether your context was compacted at
any point of this milestone, as far as you can tell (mine was, once, at 00:40:14 on 26 November; the completion
record says so); what you did NOT do.

What follows it: I apply what I accept and give you the second versions with a list of every change, for your
SECOND pass; if that pass finds no material fault, the placement of the pinned files follows in the same phase.
