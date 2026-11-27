# Brief — M2 plateau first single pass: Phase 3 (you write the report in scratch; you read my three texts)

Phase 2 is accepted. This brief continues `OPEN/brief_fsp.md` and `IN2/brief_fsp_phase2.md`: their paths, rules and
the commission stay in force, with the changes below. Nothing here authorises a commit, a staging, a push, a tag, a
placement into the repository or any network use. THIS PHASE CHANGES NOTHING IN THE REPOSITORY: everything you write
goes to `A`.

## What my review of Phase 2 found
1. My script audit of your Phase 2 (submitted tool inputs only, from a copy of your record made at 16:12:28 GMT): 122
   tool calls (92 Bash, 13 Read, 16 Write, the hand-back); ONE message with three tool calls (your own report of the
   second rule 2 breach); no error-flagged result; every Bash command with the leading `cd` and no other; no network;
   no git write; the verifier run alone in its command. It agrees with your hand-back. ONE tool call per message
   from here on, without exception: a third breach would be the same fault again.
2. The verifier edit is accepted: I read its diff in full (47 added, 5 removed, each removed line reappearing
   extended); it is my specification. The three files of `scripts/plateau_first_contact/` are accepted (I read
   `KernelAudit.lean`; the generator equals the end-strip generator up to five name substitutions).
3. The run of record is accepted. My own comparison of the nine inherited outputs with
   `docs/m2_plateau_end_strip_evidence` (16:12–16:13 GMT): all nine byte-identical. My root check (16:13:01 GMT): the
   61 export roots of my nanoda check equal the 61 names of `plateau_first_contact_kernel_axiom_audit.txt` and my
   inventory; the 179 snapshot files equal the working tree.
4. I read `failures_and_reruns.txt` and parts 1, 3, 4 and 5 of `theorem_correspondence.md`: no finding. Your five
   deviations are accepted; my own state check covers the untracked list (1,514 of 1,514 unchanged at 16:12:42 GMT).

## New paths
- `IN3` = `SP/fsp_inputs_phase3` (read-only): this brief; `my_failures.txt` (my own failures and omissions, updated;
  quote as given); `texts/` — scratch copies of my three texts to be read (`evidence_README.md`, `nanoda_README.md`,
  `commit_message.txt`); `session_record/` — what my texts and your report may cite about my own work: the snapshot
  of my clock log (entries 1–9), my state-check outputs after your two phases, my transcript-audit outputs, my
  conformance output, and `nanoda_step_outputs/` (the outputs of my eight nanoda steps and two extra checks).
- `SP/fsp_orch_evidence/nanoda` (read-only): my staged nanoda evidence, as it will stand under `EV/nanoda/` (117
  files; its `README.md` there is the same text as `IN3/texts/nanoda_README.md`).
- Rule 8 is widened for this phase by these files and by nothing else under `docs/`: everything under `EV` (your
  own evidence), and `docs/m2_plateau_first_contact_report.md` (the specification).

## Task 1 — the report, written by you, in scratch
Destination later: `docs/m2_plateau_first_single_pass_report.md`. In this phase you write it as
`A/main_text_v1.md` (no scratch name may contain the letters `report`) and place nothing.

It is the milestone's hand-back document. The commission asks of the hand-back: "map each target to its checked
declaration, give its hypotheses and exact offset range, and distinguish newly run checks from inherited evidence.
If a target fails, identify the first missing implication and label any partial theorem precisely. Verify the final
diff and preservation against the starting baseline." Write for a reader who has the commission and the
specification but none of our briefs. Plain prose; no sales language; exact offsets; by party.

Contents, in this order:
- **Head** (one paragraph): branch, baseline, the commission's record, the evidence folder, the specification
  (`docs/m2_plateau_first_contact_report.md` §§2, 3.1–3.3, 4 and 8, whose first-contact results are paper
  deductions); the tag convention you use; who did what, in one or two sentences; that it is a Lean milestone and
  which tools were run (Lean and Lake by both parties; the verifier by you; the exporter and nanoda by me) and which
  were not (no concrete stage was evaluated; no simulation; no network).
- **Summary**: at most six numbered items — what is now kernel-checked, under which hypotheses; the exact offsets;
  the two bounds; that every result about a pair of returns is conditional; what stays open.
- **1. Setting**: the commission's notation (σ_r, V_r, h_r, δ, M, S_k) with the Lean terms; the collision
  hypotheses; the two new definitions and why they exist.
- **2. Targets and declarations**: one compact table with EVERY target of commission sections 2–5 — target (short) |
  declaration | module | hypotheses | exact offset range | relation to the commissioned form. Generate it by script
  from part 1 of `EV/theorem_correspondence.md` (nothing retyped; you may abbreviate the hypotheses by a legend, e.g.
  O for the two oddness facts, L for `i < j`, D for `BlankReturnDataEq i j`, W for `FirstSinglePass i j τ`, R for the
  rank and membership hypotheses — define the legend exactly). Say that the full table, all 45 elaborated statements,
  the helpers and the inherited results are in `theorem_correspondence.md`. Then the two principal statements in
  full, `first_single_pass_shadow` and `first_single_pass_contact`, copied by script from
  `EV/plateau_first_contact_theorem_statements.txt`.
- **3. How the proofs go**: per module, in a few sentences each, following the commission's routes (its sections
  2–5); the three notes of your Hand-back 1 on the routes; how the least-element step is proved. No target failed:
  say so only as far as you have checked it (all 30 fixed statements proved as fixed; conformance by both parties).
- **4. Where the fixed statements differ from the commission's wording**: the points (a)–(e) of the Phase 1 brief,
  as decisions of the session, each with what the commission says and what the Lean statement says; and anything
  else you found that differs.
- **5. Checks: newly run, and inherited**: a table — check | by whom | when (GMT) | result | where recorded. Newly
  run: your module builds and explicit compiles; the two conformance checks; the dry run; the refusal rehearsal; the
  verifier's run of record; the identity of the nine inherited outputs (both parties); the two new outputs; my
  exporter and nanoda check with its controls (say plainly that it is the session's own and NOT independent); my
  state checks against the baseline hash lists. Inherited, not rerun: the earlier milestones' evidence and the
  reviews of them, named only as far as a file you may read records them.
- **6. Preservation and the diff against the baseline**: what differs from `6abe849a` in the working tree when you
  write (the one modified tracked file with its numstat and what the five removed lines became; the new files by
  directory); what both parties checked (hash lists; `git diff`); that no existing Lean source, statement, evidence
  file, toolchain or dependency file differs. Say that the checks after the final placement and after the commit are
  made by the session and reported to the author, since no committed file can record them.
- **7. What is not proved**: the commission's last paragraph of section 6, in substance and exactly: deferred items;
  a shifted discrepancy gives no contradiction to the original data equality; collision existence and determination
  on R remain open; later admissibility of δ is not shown; nothing computes τ. No sentence may suggest that a
  collision exists or does not exist, that every odd return is isolated, or that anything slides or propagates.
- **8. Provenance, failures and breaches, by party**: short, with pointers to `failures_and_reruns.txt`, its
  addendum (to be made in the last phase) and `IN3/my_failures.txt` (quote my list as given, marked as stated by the
  session). Your two rule 2 breaches and my omissions belong here in one sentence each.

Rules for the text:
- 1,800 to 2,800 words of prose, not counting tables, code blocks and the head (count by a script and report the
  count and the rule you counted by).
- Tags: a text in backticks immediately before `[M2:path:n]` is verbatim from line n of the repository file `path`
  (`[M2:path:n-m]`: lines n to m, each stripped of its indentation, joined by single spaces); immediately before
  `[C:n]` it is verbatim from line n of the commission (`OPEN/commission_fsp.txt`, 75 lines). Quotation marks only
  around a source's own words. Check every tag by a script of yours (`A/cite_check_main_v1_out.txt`).
- Every number, time and hash comes from a file you read at that moment; for my work, from `IN3/session_record/`
  (cite it as the session's record). A sentence with "all", "every", "only", "none", "no … was" or a count is an
  exhaustive claim that you have checked as such — or reword it.
- Say "kernel-checked" only of what the pinned Lean compiled in a run that the evidence records. My nanoda check is
  a second check of the same declarations by a different checker, run by the session; call it that.
- Attribute by party: what you wrote, what I wrote (the fixed statements; the texts of the verifier's insertions
  (iv), (v), (vi); the briefs), who ran which check. No blanket conduct sentence.

## Task 2 — your adversarial reading of my three texts (scratch copies in `IN3/texts/`)
Read each against the sources (the four modules, `EV`, `SP/fsp_orch_evidence/nanoda`, `IN3/session_record/`, the
commission, the briefs) as a reviewer who wants to find what is wrong: a false or unsupported sentence; a number,
time, hash or count that the sources do not give; an exhaustive claim that fails; a forward statement that may not
hold when the file is committed; a sentence that attributes work to the wrong party; a statement that goes beyond
what the Lean theorems say; a "kernel-checked" or "independent" too many. The README describes the evidence folder
AS IT WILL BE after the last phase: for each entry that does not exist yet, say whether the plan in this brief and
in the texts makes it true, and what must be produced for it.
Write `A/review_of_session_texts_pass1.txt`: findings numbered, each marked MATERIAL (it stops the placement until
changed) or WORDING (recorded; I decide), with the text, the line, what is wrong, the evidence, and a proposed
replacement. End with the counts by text and class. Do not edit my texts.

## Hand-back 3 (concise)
First line `PHASE 3 COMPLETE: report draft in scratch; first reading done; nothing placed` or `STOPPED: …`. Then:
the draft (path, lines, bytes, sha256, word count); your tag check (how many tags, failures); anything in the
commission's hand-back paragraph that the draft cannot satisfy and why; the findings of your reading as counts by
text and class, and each MATERIAL finding in one line; every failure, rerun, breach and harness display with its
clock reading; what you did not do. Do NOT start any other phase.
