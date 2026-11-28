# Brief — M2 shifted records and terminal sliding: Phase 3 (you write the report in scratch; you read my three texts)

Phase 2 is accepted. This brief continues `OPEN/brief_pts.md` and `IN2/brief_pts_phase2.md`: their paths, rules and
the commission stay in force, with the changes below. Nothing here authorises a commit, a staging, a push, a tag, a
placement into the repository or any network use. THIS PHASE CHANGES NOTHING IN THE REPOSITORY: everything you write
goes to `A`.

## What my review of Phase 2 found
1. My script audit of your Phase 2 (submitted tool inputs only, from a copy of your record made at 00:04:32 GMT on
   2026-11-28): 109 tool calls (78 Bash, 2 Edit, 17 Read, 11 Write, the hand-back); no message with more than one
   tool call; ONE error-flagged result (23:36:53, the Edit before a Read that you reported); every Bash command with
   the leading `cd` and no other; no network; no git write; 32 commands that write into the repository, each alone in
   its command. It agrees with your hand-back.
2. ONE finding that your logs do not record: rule 1 of the first brief says "Absolute paths everywhere", and 54 of
   your 78 Bash commands of Phase 2 name a repository path in relative form (`scripts/…`, `docs/…`,
   `TurmiteLean/…`), 32 of them writing there; in Phase 1 it was 5 of 26, none writing
   (`IN3/session_record/orchestrator_transcript_audits_to_phase2.txt`, last section). The working directory was the
   repository each time, so every path resolved as intended, and I found no file in a wrong place; it is a breach of
   the rule's letter. I did not notice it in my review of Phase 1 (my failure 4). FROM HERE ON: absolute paths in
   every command, as the rule says. Record the breach in your conduct log and in the addendum of the last phase.
3. The verifier edit is accepted: I read its diff in full (45 added, 5 removed, each removed line reappearing
   extended or re-wrapped as you describe); it is my specification. The three files of
   `scripts/plateau_terminal_sliding/` are accepted (`KernelAudit.lean` and the generator differ from their
   first-contact models by the name substitutions only; I read both diffs).
4. The run of record is accepted. My own comparison of the eleven inherited outputs with
   `docs/m2_plateau_first_single_pass_evidence` (00:05:16 GMT): all eleven byte-identical. My conformance rerun on the
   final modules (00:05:28–00:05:31 GMT): exit 0, file and output identical to my Phase 1 run.
5. My exporter and nanoda check (mine, NOT independent; 00:05:39–00:08:28 GMT, one process at a time, while you were
   idle): `Checked 3554 declarations with no errors`; the read-back matched 3,554 records; the three fixture controls
   and eight mutation controls behaved as expected; the 96 export roots equal the 96 names of
   `plateau_terminal_sliding_kernel_axiom_audit.txt` and my inventory; the 96 constants as Lake built them are
   identical to the freshly built ones; the 167 snapshot files equal the working tree. The figures are in
   `IN3/session_record/nanoda_step_outputs/` and in my clock log, entry 7.
6. I read `failures_and_reruns.txt` in full, the first 60 lines of `verifier_runs.txt` and parts 1, 3, 4 and 5 of
   `theorem_correspondence.md`: no finding; part 2 I checked by script (the 36 statement blocks of the verifier's
   output stand in it verbatim). Your deviations are accepted. The scripts and outputs of Phase 2 that stayed in `A`
   (how the three script files were made and pre-tested, the dry-run analysis, the generator of `verifier_runs.txt`,
   the step-0a record, the step-8 checks) will be placed in the last phase, under `EV/process/subagent_phase2/`.
7. My own failures so far are in `IN3/my_failures.txt` (six items).

## New paths
- `IN3` = `SP/pts_inputs_phase3` (read-only): this brief; `my_failures.txt` (quote as given); `texts/` — scratch
  copies of my three texts to be read (`evidence_README.md`, `nanoda_README.md`, `commit_message.txt`; first
  versions); `session_record/` — what my texts and your report may cite about my own work: the snapshot of my clock
  log (entries 1–8), my state-check outputs after your two phases, my transcript-audit outputs, my fixed-statement
  file, my conformance output, and `nanoda_step_outputs/` (the outputs of my eight nanoda steps and two extra
  checks).
- `SP/pts_orch_evidence/nanoda` (read-only): my staged nanoda evidence, as it will stand under `EV/nanoda/` (117
  files) EXCEPT its `README.md`: the text under review is `IN3/texts/nanoda_README.md`, and the README that will be
  placed is the reviewed text, not the copy in that folder.
- Rule 8 is widened for this phase by these files and by nothing else under `docs/`: everything under `EV` (your
  own evidence), and `docs/m2_plateau_first_contact_report.md` (the specification).

## Task 1 — the report, written by you, in scratch
Destination later: `docs/m2_plateau_terminal_sliding_report.md`. In this phase you write it as `A/main_text_v1.md`
(no scratch name may contain the letters `report`) and place nothing.

It is the milestone's hand-back document. The commission asks of the hand-back: "Hand back a concise mapping from
each target to its declaration, with exact hypotheses, witness fields, offset ranges and terminal bound. Identify any
missing implication or weaker result explicitly. Distinguish checks actually run from earlier evidence and credit
proof authors, reviewers and tool-generated outputs accurately. Verify the final diff and preservation against the
starting baseline." Write for a reader who has the commission and the specification but none of our briefs. Plain
prose; no sales language; exact offsets and timestamps; by party.

Contents, in this order:
- **Head** (one paragraph): branch, baseline, the commission's record, the evidence folder, the specification
  (`docs/m2_plateau_first_contact_report.md`, §5 from "The shifted pairs" through "Terminal normal form", whose
  results are paper deductions); the tag convention you use; who did what, in one or two sentences; that it is a
  Lean milestone and which tools were run (Lean and Lake by both parties; the verifier by you; the exporter and
  nanoda by me) and which were not (no concrete stage was evaluated; no simulation; no network).
- **Summary**: at most six numbered items — what is now kernel-checked, under which hypotheses; the exact ranges
  (the criterion for k + 2 ≤ τ; the four differences for τ − 2 ≤ k ≤ τ + 1); the slide and the terminal bound; that
  every result about a pair of returns is conditional; what stays open.
- **1. Setting**: the commission's notation (σ_r, V_r, R_r, δ, M, S_τ) with the Lean terms; the collision
  hypotheses; τ and `FirstSinglePass` as inherited from commit c2d8f0d7; that this milestone adds no definition.
- **2. Targets and declarations**: one compact table with EVERY target of commission sections 2–5 — target (short) |
  declaration | module | hypotheses | witness | exact offset range or timestamp | relation to the commissioned form.
  Generate it by script from part 1 of `EV/theorem_correspondence.md` (nothing retyped; you may abbreviate the
  hypotheses by a legend, e.g. O for the two oddness facts, L for `i < j`, D for `BlankReturnDataEq i j`, W for
  `FirstSinglePass i j τ` — define the legend exactly). Say that the full table, all 36 elaborated statements, the
  helpers and the inherited results are in `theorem_correspondence.md`. Then three statements in full,
  `shifted_data_iff`, `two_step_slide_iff` and `terminal_sliding`, copied by script from
  `EV/plateau_terminal_sliding_theorem_statements.txt`. State the terminal bound in words beside the third.
- **3. How the proofs go**: per module, in a few sentences each, following the commission's routes (its sections
  2–5); your three departures (the record projection `StoredArcState.π_congr` with a membership in each record; the
  induction on a bound; `three_record_differences` proved from the witnesses). No target failed: say so only as far
  as you have checked it (all 28 fixed statements proved as fixed; conformance by both parties). "Identify any
  missing implication or weaker result explicitly": say that there is none, if that is what the evidence shows, and
  name the one place where a statement is stated with fewer hypotheses than commissioned.
- **4. Where the fixed statements differ from the commission's wording**: the points (a)–(d) of the note in the
  Phase 1 brief, as decisions of the session, each with what the commission says and what the Lean statement says;
  and anything else you found that differs.
- **5. Component persistence** (the commission's section 6: "If the main proofs avoid persistence, say so in the
  report."): what the proofs use instead, with the evidence; what must not be read into it.
- **6. Checks: actually run, and earlier evidence**: a table — check | by whom | when (GMT) | result | where
  recorded. Run in this milestone: your module builds and explicit compiles (before and after step 0a); the two
  conformance checks; the dry runs; the refusal rehearsal; the verifier's run of record; the identity of the eleven
  inherited outputs (both parties); the two new outputs; my exporter and nanoda check with its controls (say plainly
  that it is the session's own and NOT independent); my state checks against the baseline hash lists. Earlier
  evidence, not rerun: the earlier milestones' evidence and the reviews of them, named only as far as a file you may
  read records them.
- **7. Preservation and the diff against the baseline**: what differs from `c2d8f0d7` in the working tree when you
  write (the one modified tracked file with its numstat and what the five removed lines became; the new files by
  directory); what both parties checked (hash lists; `git diff`); that no existing Lean source, statement, evidence
  file, toolchain or dependency file differs. Say that the checks after the final placement and after the commit are
  made by the session and reported to the author, since no committed file can record them.
- **8. What is not proved**: in substance and exactly — persistence at τ + 1 or of unrelated components;
  admissibility of δ at shifted stages from mask equality alone; reflection, a general component classification, a
  reachability proof; the stopping condition concerns the immediate +2 successor and classifies no later pair; a
  shifted discrepancy contradicts nothing about the original pair; collision existence and determination on R
  remain open; nothing computes τ or n. No sentence may suggest that a collision exists or does not exist, that
  every collision "slides", or that anything propagates unconditionally.
- **9. Credits, provenance, failures and breaches, by party**: who wrote the proofs (you) and who fixed the
  statements (I); who reviewed what (I: the four modules read in full, the script audits of your record, the
  conformance check, the nanoda check, the readings of your texts; you: the readings of my texts); which files are
  tool output (the thirteen verifier outputs, the build and compile outputs, the nanoda logs) and which party ran
  the tool; then failures and breaches, short, with pointers to `failures_and_reruns.txt`, its addendum (to be made
  in the last phase) and `IN3/my_failures.txt` (quote my list as given, marked as stated by the session). Your
  breaches (the git status form; the relative paths) and my failures belong here in one sentence each.

Rules for the text:
- 1,800 to 2,800 words of prose, not counting tables, code blocks and the head (count by a script and report the
  count and the rule you counted by).
- Tags: a text in backticks immediately before `[M2:path:n]` is verbatim from line n of the repository file `path`
  (`[M2:path:n-m]`: lines n to m, each stripped of its indentation, joined by single spaces); immediately before
  `[C:n]` it is verbatim from line n of the commission (`OPEN/commission_pts.txt`, 71 lines). Quotation marks only
  around a source's own words. Check every tag by a script of yours (`A/cite_check_main_v1_out.txt`).
- Every number, time and hash comes from a file you read at that moment; for my work, from `IN3/session_record/`
  (cite it as the session's record). A sentence with "all", "every", "only", "none", "no … was" or a count is an
  exhaustive claim that you have checked as such — or reword it.
- Say "kernel-checked" only of what the pinned Lean compiled in a run that the evidence records. My nanoda check is
  a second check of the same declarations by a different checker, run by the session; call it that.
- Attribute by party: what you wrote, what I wrote (the fixed statements; the texts of the verifier's insertions
  (iv), (v), (vi); the replacement text of step 0a; the briefs), who ran which check. No blanket conduct sentence.

## Task 2 — your adversarial reading of my three texts (scratch copies in `IN3/texts/`)
Read each against the sources (the four modules, `EV`, `SP/pts_orch_evidence/nanoda`, `IN3/session_record/`, the
commission, the briefs) as a reviewer who wants to find what is wrong: a false or unsupported sentence; a number,
time, hash or count that the sources do not give; an exhaustive claim that fails; a forward statement that may not
hold when the file is committed; a sentence that attributes work to the wrong party; a statement that goes beyond
what the Lean theorems say; a "kernel-checked" or "independent" too many. The README describes the evidence folder
AS IT WILL BE after the last phase: for each entry that does not exist yet, say whether the plan in this brief and
in the texts makes it true, and what must be produced for it. The commit message's paragraph "Who wrote what" and
the README's section "Who did what" are read sentence by sentence: is each true of the commit as it will be? The
attribution line and the two lines after it are the author's standing formula for this series and stay verbatim;
say what you find about them, as a finding for the author, without proposing to change them.
Write `A/review_of_session_texts_pass1.txt`: findings numbered, each marked MATERIAL (it stops the placement until
changed) or WORDING (recorded; I decide), with the text, the line, what is wrong, the evidence, and a proposed
replacement. End with the counts by text and class. Do not edit my texts.

## Hand-back 3 (concise)
First line `PHASE 3 COMPLETE: report draft in scratch; first reading done; nothing placed` or `STOPPED: …`. Then:
the draft (path, lines, bytes, sha256, word count); your tag check (how many tags, failures); anything in the
commission's hand-back paragraph that the draft cannot satisfy and why; the findings of your reading as counts by
text and class, and each MATERIAL finding in one line; every failure, rerun, breach and harness display with its
clock reading; what you did not do. Do NOT start any other phase.
