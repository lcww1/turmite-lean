# Brief — M2 verifier repairs and terminal companion contact: Phase 4 (your adversarial reading of my note; the report, in scratch)

Phase 3 is accepted: your blind pass is frozen and I have read it in full. This brief continues the earlier ones:
their paths, rules and the commission stay in force, with the changes below. Nothing here authorises a staging, a
commit, a push, a tag or any network use. Git stays READ-ONLY. THE REPOSITORY IS NOT CHANGED IN THIS PHASE. No Lean,
Lake or verifier run (the rule of Phase 3 stands for the whole paper part).

## What my review of Phase 3 found
1. My script audits (from a copy of your record made at 14:54:16 GMT on 2026-11-28): 46 tool calls (17 Bash, 15
   Read, 9 Edit, 4 Write, the hand-back); every message with exactly one tool call; no error-flagged result; no git
   write; nothing written outside `A`; one command with a relative repository path (14:33:55), as you reported; the
   two `cd` inside no-op subshells (14:51:55, 14:52:30), as you reported. State check identical to the one after
   Phase 2. Your pass: sha256 `2d9f5245…ac70`; my own citation check of it: 85 tagged quotations, 0 failures.
2. I found no error in the pass. It and my note (written before, frozen at 13:20 GMT, sha256
   `9ad89802c9dcacf8a279a30cb6f1b92943fa055d4e682cd776cc53a1350629b1`) agree, independently, on: the unpacking; x ≠ y
   and y outside M; the common sites and companions; δ = 0 on the role arc and δ = 1 on the other; no persistence
   needed; the witness in the node-7 domain (ρ = 3) or the node-11 domain (ρ ≥ 4); which record sees it; nothing
   carried back; no exclusion; the stop.
3. What your pass has and my note has not: the role labels at the ORIGINAL return as inherited theorems
   (`node7_role_history`, `node11_role_history`); M off K2 of v by symmetry; the anchor reading (B2 / B3 at u + 2;
   no anchor of K at u; the E anchor); that every collision with ρ ≤ 4 is terminal; the interval statement for the
   role half-edges.
4. What my note has and your pass has not — TO BE CHECKED BY YOU before any of it enters the report: (L) the role
   label natParity (r + 1) of every component attached by any lap r, with no collision hypothesis; (C) its
   consequence for every offset k < ρ, not only 2 and 3; the class of a mask cell and the selection rule; that for
   ODD ρ ≥ 5 the terminal witness is NOT a first-contact cell (your pass leaves the identity OPEN); (T) the
   equivalence: the +2 successor fails to be a collision exactly when M meets `Node7Domain blank u` or
   `Node11Domain blank u` (both directions); the three formulations F1–F3.
5. An error of MINE in my note, found by me on reading your pass: section 4 says "The same cell is in the
   corresponding domain of v (same counts, tilings and companions at the offsets ≤ 3 …)". At ρ = 3 the companions of
   the laps u + 3 and v + 3 differ at the contact cells, so this is false in general for the node-11 domain; it
   holds for the witness of each case. Your remark on a cell lying in a domain "at one return only" is the correct
   statement. (`IN4/my_failures.txt`, item 6.)

## New paths
- `IN4` = `SP/vrc_inputs_phase4` (read-only): this brief; `orchestrator_note_paper.md` (my note, as frozen);
  `my_failures.txt` (my own failures so far — quote it as given, marked as stated by the session).

## Step 1 — your adversarial reading of my note (scratch only; BEFORE the report)
Read `IN4/orchestrator_note_paper.md` in full, against the sources and against your pass. Check every step of its
sections 1–4 and 8, and every "KT" it names (does the declaration exist, with that statement, under those
hypotheses?). In particular: the proof of (L) for odd and for even r (which certificate, which origin label, which
lemma); (C) and its consequences (a)–(e); the class and the value natParity (ρ + 1) for a contact cell; the odd-ρ
conclusion; both directions of (T), with the exact hypotheses each direction uses (which need u < v, which need
`FirstSinglePass`, which need only the data); F1–F3 as statements (would they elaborate as written? say what you
would change — on paper, no Lean). Write `A/review_of_session_note.txt`: findings N-1, … each MATERIAL (the step is
wrong or unsupported: it does not enter the report) or WORDING, with the counts at the end; for each of the six
items of point 4 above say CONFIRMED (with the lemmas you used), CONFIRMED WITH A CHANGE (state it) or NOT CONFIRMED.
A step of mine that you cannot confirm is reported as mine and unconfirmed, or left out — never silently repaired.

## Step 2 — the report, in scratch: `A/main_text_v1.md`
(The repository file will be `docs/m2_verifier_repair_terminal_contact_report.md`; in `A` no file name contains the
letters `report`.) One document, three parts, at most 5,200 words in all by your counting script (code spans and
citations count):

Title; a line naming the branch and the baseline; then
- **Summary** (at most 160 words): the verifier result first (what was repaired, one production run, thirteen
  outputs identical), then the paper verdict (no exclusion; what is new; the first unsupported implication).
- **Part A — the verifier** (at most 1,600 words). A1 the two findings, each REPRODUCED on the baseline (what the
  baseline did, in which control). A2 the guard as repaired: the reservations (80, unchanged, closed), the rule
  R1–R3 over every existing proper ancestor, the reservation in any letter case; what is preserved; the commission's
  cases against the controls (a table: group, cases, baseline → repaired). A3 the validation as repaired (V1–V5; the
  private form as Lean printed it; the pattern); what is NOT changed (`KernelAudit.lean`, the other five stages) and
  why. A4 the controls for finding 2, one line each with the observed result. A5 the production run and the
  thirteen comparisons; the 36 and 96. A6 limits and open points, each named exactly: the first-contact stage's
  identical pattern (line 320 of the baseline) left as it is; a public record outside the stage's namespace still
  rejected; the Parity stage's inventory by name prefix; an existing ancestor that is a file; the over-refusals of
  the letter-case lines (your O1, O2); the two unapplied WORDING findings on my lines; my decision not to add
  yesterday's archive to the list. Say who decided what: the specifications G and V, the choice of an inline
  validation, the list left at 80 and the letter-case lines are the session's; the implementation of G and V, the
  control scripts and every run are yours.
- **Part B — the paper audit** (at most 2,800 words; "a concise paper audit with exact declaration references").
  Built from YOUR pass; add from my note only what step 1 confirmed. Sections: B0 setting and status words; B1
  premises; B2 the witness, three cases, treated separately; B3 the label test (with (L) if confirmed); B4 the
  decision domains (membership at both returns; (T) if confirmed, with its exact hypotheses); B5 which record sees
  the witness, and what carries back; B6 the witness and the first-contact cells (the class rule if confirmed; what
  stays OPEN); B7 the missing implication, its tests, circularity; B8 verdicts, one per case and one overall, in the
  commission's terms (section 6); B9 candidates for formalisation, smallest formulations, dependencies, no Lean.
  Statuses KT / EP / NP / OPEN at every step, as in your pass. For every NP say WHOSE it is: "both" (in your blind
  pass and in my note, independently), "subagent" (your pass), or "session, checked by the subagent in Phase 4" (my
  note, confirmed in step 1). The hint in my Phase 3 brief (to search the library for declarations about a cell in
  the witness's situation) is disclosed in Part C.
- **Part C — provenance** (at most 650 words): what was actually run in this milestone and by whom (the control
  suites; the two full runs in the isolated copy, twice; the one production run; my read-only comparisons) against
  earlier evidence not rerun (no exporter, no nanoda in this milestone; the earlier milestones' evidence); credits
  by party; failures, reruns and breaches BY PARTY — yours from your logs, mine quoted from `IN4/my_failures.txt` —
  each with its time; what is NOT claimed (no theorem was added; Part B is not kernel-checked; whether a collision
  exists and determination on R remain open).

Rules for the text: citations as in your pass (`[M2:path:line]`, `[C:line]`), every tagged quotation verified by
your checker; every number from an output or a file you name; "kernel-checked" only for inherited theorems, never
for a deduction of Part B; no blanket conduct sentence; no file of `A` cited by a name that will not exist in the
evidence folder — where the text points to evidence, use the path it WILL have under
`docs/m2_verifier_repair_terminal_contact_evidence/`: `regression/` (your final scripts, README and logs of record),
`regression/phase1/` (the Phase 1 runs' logs), `verify_parity_output.txt` (the production run's output),
`verifier_diff.txt`, `after_run_checks_output.txt`, `process/` (briefs, readings, logs, my note as
`process/orchestrator_note_paper.md`, your pass as `process/paper_pass1.md`). Do not create those files: the
placement is the next phase.

Keep, beside the text: its generator or template if you use one, the word count output, `A/cite_check_main_v1_out.txt`.
`A/main_text_v1.md` is frozen when you hand back (later changes go into `_v2`).

## Hand-back 4 (concise)
First line `PHASE 4 COMPLETE: reading of the note done; first version of the report in scratch; nothing placed` or
`STOPPED: …`. Then: the reading (counts; each finding in one line; the six items with their verdicts); the text
(path, sha256, lines, words in all and per part, citation check); what of my note you did NOT take over and why;
every failure, rerun, breach and harness display with its clock reading — count your messages with more than one
tool call, your commands with a relative repository path and your commands with a second `cd` before you write
"none"; what you did not do.
