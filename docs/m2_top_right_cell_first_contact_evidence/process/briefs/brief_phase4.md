# Brief — M2: the top-right footprint cell and first contact — Phase 4 (the report's first version and your staging tree; nothing placed)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules 1
to 16) and the briefs of Phases 2 and 3 stay in force with the changes stated here. This brief is
`P4/brief_trf_phase4.md`, `P4` = `/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_phase4` (read-only; it
also holds `session_figures.txt`, `my_failures.txt` and `replacement_passages.md`). The commission wins over every
brief. Nothing here authorises a push, a tag, an amend, a change of any file in the repository, staging, a commit, a
run of Lean, Lake, a verifier or a driver, or any network use. **In this phase you write NOTHING into the repository
and you start NO Lean, Lake, verifier or driver process**: every file you make lies under `A`
(`/private/tmp/claude-501/s/287161708042/scratchpad/trf`). ONE tool call per message, as before.

## 1. What stands after Phase 3
- Phase 3 is accepted. My script audit of your record (51 tool calls from my send stamp) finds no message with more
  than one tool call, no command without the leading `cd`, none with a second `cd`, no git mutation, no network
  command; the two error-flagged results are the two Reads you logged. My own checks of your three runs are items F1
  to F5 of `P4/session_figures.txt` (14 of 14 and 5 of 5 identical to the parent blobs and to the working tree; the
  new driver's five files identical to your development run); my state check: 21 entries, nothing staged, every
  baseline file unchanged.
- The six new files stay FROZEN at the digests of the Phase 3 brief. `EV`
  (`docs/m2_top_right_cell_first_contact_evidence`) holds the fourteen outputs of run 1 and nothing else; `REC`
  (`/private/tmp/claude-501/s/287161708042/scratchpad/trf_record`) holds the two focused runs' destinations. Do not
  touch either in this phase (read only).

## 2. Task A — the report, first version (in scratch)
The commission: "Use a fresh sibling module and new paths for the verbatim issued prompt, proof report and evidence."
and, of the hand-back: "Hand back the full commit and parent, added paths, public name and exact type, where the
witness and the two lap-to-departure implications are proved, the two replacement passages, verification results and
preservation counts. If an obligation remains open, give its exact Lean proposition and the strongest checked result.
Reserve “formalised” for a checked proof of the contract."

Write `A/final/main_text_v1.md` (create `A/final/`). It will be placed in a later phase as
`docs/m2_top_right_cell_first_contact_report.md`. Plain Markdown; lines of at most 118 characters outside code blocks
and tables. Length: sections 1 to 4 and 6 to 9 together aim for 2,200 to 2,800 words, hard limit 3,200 (count them
with a script that leaves section 5 out); section 5 is given. Sections, in this order, with these headings:

1. `## 1. Status` — four or five sentences: what is now kernel-checked (ONE public theorem, its name); that it is a
   checked proof of the commission's statement contract (this is the one place where the word "formalised" may be
   used, and only of that contract); that the theorem is CONDITIONAL on its five hypotheses; what stays open, in the
   commission's words ("The reachability obstruction for ρ ≥ 4 remains open."; "Whether c★ = x remains open in
   general."; "The commission supplies no base anchor, terminal-pair example or exclusion, or reachability
   conclusion."); that the reviewed note is unchanged and two replacement passages are in section 5; that the work
   is one local commit on the branch (no hash: the report cannot hold the hash of the commit that adds it).
2. `## 2. Starting point` — the baseline commit and its sole parent, the toolchain, the branch (items A2 to A4); the
   reviewed note `docs/m2_rho_ge_four_audit_corrections_note.md` and the lines the commission points to (19–33, 66,
   75); the verbatim record; the source snapshot: the six new files with lines, bytes and sha256 (the module and
   the five driver files); no existing file changed.
3. `## 3. The theorem and the contract` — the public name and its module; the hypotheses, exactly and in order; the
   conclusion in one line; then the elaborated statement VERBATIM in one code block, copied by script from
   `REC/focused_top_right_cell/plateau_top_right_cell_theorem_statements.txt` (say that this is Lean's own print,
   with fully qualified names and proof terms printed). Then, in prose: the commission's notation (`t(r)`, `F`,
   `TopRight`) and how the statement writes it out (the exact return times, the half-open walk footprint, the three
   conjuncts of TopRight); that c★ is chosen once, before the quantifier over y (the order `∃ c, … ∧ ∀ y, …` in the
   statement); that `SinglePass`'s visit count is for the lap u + ρ (`Contact.lean:52`, quote the definition by
   script); that the theorem is uniform in ρ and has no slide-failure hypothesis, and how the commissioned case
   (4 ≤ ρ and failure of the immediate +2 slide, in Lean `¬ BlankReturnDataEq (u + 2) (v + 2)`) and ρ = 4 are
   discharged BY ELABORATION (item C1, examples (3) and (4); and your own conformance file of Phase 1, by your logs);
   that no second public form for a prescribed cell was published (a decision of the session, item B2) and that the
   helper for arbitrary one-departure cells, `one_departure_ne_singlePass`, is private.
4. `## 4. Proof` — say first, each with its line range in the module: WHERE THE WITNESS IS PROVED
   (`topRight_footprint_witness`) and WHERE THE TWO LAP-TO-DEPARTURE IMPLICATIONS ARE PROVED (the one private theorem
   `lap_visit_departure_pos`, and the two lines of `singlePass_two_departures` that apply it: to the lap u + ρ and to
   the later lap j) — take every line number from the file as it is now. Then the route of the proof against the
   three bullets of the commission's source route, bullet by bullet, naming the inherited declarations used (the
   module docstring has them); where your proof departs from that route or uses the alternative it allows, say so
   plainly (from your Phase 1 hand-back and log); the eight private helpers in one line each. State of each bridge:
   "Derive each bridge in Lean or import a declaration that supplies it" — say which were derived in the module and
   which are inherited declarations. In prose use c★ (the theorem's `c`) and y; never use the letter x for a generic
   cell (it is the selected offset-3 companion, about which this milestone states nothing); where you quote a Lean
   line that binds a variable named `x`, say that it is a bound variable.
5. `## 5. Two replacement passages for the reviewed note` — the file `P4/replacement_passages.md`, inserted
   UNCHANGED, byte for byte (it begins with this heading). It is the session's text. Check by script that its bytes
   occur exactly once in your file. You do NOT edit it: you READ it against its sources as an adversarial reviewer
   (the note's lines 66 and 75; `TurmiteLean/Parity/NonRepetition.lean` lines 185 to 262;
   `TurmiteLean/Parity/ReturnChronology.lean` lines 40 to 60; the module; the commission's section 3) and report
   every finding in the hand-back — a wrong fact, a sentence stronger than its source, a clause of the commission's
   section 3 that the text does not meet, a cross-reference to a section of your text that does not hold what it
   says (it refers to "section 6.2" and "section 4").
6. `## 6. Verification` — five short subsections:
   `### 6.1 Builds` (your explicit build and compiles of the module, the repository build: commands, times, exit
   statuses, job counts from your logs; warnings: none or which);
   `### 6.2 The statement against the contract` (items B1, C1 to C3: fixed before the brief; closed verbatim; the
   contract in the commission's notation closed; the commissioned case and ρ = 4 closed; printed types equal; the
   captured signature equals the target after the stated normalisation and is pinned byte for byte by the driver's
   W11; and your own conformance results, by your logs);
   `### 6.3 The focused driver` (the commission: "Use the established focused procedure in
   docs/m2_plateau_mask_arcs_slide_failure_report.md §§5.2–5.5."; what the five files are, one or two lines each, and
   that they were made from the five files of `scripts/plateau_slide_failure/` by replacements; the run of record:
   start, end, exit, last line; the inventory by defining module and exact kernel identity: 24 = 1 public theorem +
   8 private helpers + 15 generated auxiliaries, with a table of all 24 — index, kind, defining module, name,
   dependencies — made by script from the run of record's files, and where the kernel identities are; only the three
   foundations occur; the source scan and what it excludes; the controls: how many, and that each behaved as
   required, from your results file; items E1 to E3, with the limit of E2 stated as what it is);
   `### 6.4 The exporter and nanoda check` (items D1 to D6, in your own words but with the figures as given; say
   exactly what kind of independence it has and has not; the reconciliation of the roots with the two other
   inventories, and that the driver's inventory was not produced blind to the session's counts);
   `### 6.5 The accepted verifier and the F2/F3 driver` (the two runs, each once: start, end, exit, last line, line
   count; the fourteen outputs identical to their parent blobs in
   `docs/m2_plateau_mask_arcs_slide_failure_evidence/` and the five to those in
   `docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence/focused/`, by your comparison and by the
   session's, items F1 and F2; what else run 1 wrote, item F4; the destinations: the verifier wrote into the new
   evidence folder, the two focused drivers into a scratch parent because each refuses a destination beneath a
   `docs/` directory whose name ends in `_evidence`, and copies are placed in the evidence folder with their
   digests; the new theorem's checks are recorded separately, in `focused/` — see section 3 below for the names).
7. `## 7. Preservation` — the three baseline lists and that every check found them unchanged (item G, and your own
   `shasum -c` runs): 9,077 inherited tracked paths, among them 816 Lean files, the frozen M6 files and every prior
   report; 8,374 files in 111 archive directories; no path added inside an inherited archive; the author's 1,514
   untracked files, count and digest only. Say how "the frozen M6 files and all prior reports are unchanged" follows
   (the tracked list covers every tracked file). What is new: the record, the module, the five driver files, the
   evidence folder, this report. The comparison of the COMMIT's tree with d1a25f27 by path, mode and blob can only be
   made after the commit: say that it is the session's check after the commit, reported to the author, and that this
   report cannot contain it; the last recheck of the private baseline before the commit is recorded in the evidence
   folder (`orchestrator_checks/`), not here.
8. `## 8. Limits, failures and unverified claims` — by party and exhaustively from the logs: (a) open obligations:
   say whether any obligation of the commission's sections 1 to 4 remains open in Lean and, if one does, give its
   exact Lean proposition and the strongest checked result; if none does, say so and say what is NOT covered by the
   theorem (the uniqueness of the top-right cell is a paper remark; evenness, the increment and mask membership are
   not exported for the named cell; the arc-location argument keeps its paper status; nothing about x); (b) what
   the driver does not establish (your own list, and the limit of item E2); (c) the nanoda check's standing (the
   heading of item D); (d) your own breaches and failures with counts from your logs (item H gives the session's
   counts: compare, and report a difference instead of adjusting), and the session's own list by reference to
   `process/my_failures.txt` with its item count; (e) what nobody verified: the proofs of inherited theorems were
   not re-read (they are kernel-checked through the build and re-checked by nanoda as dependencies); executable
   behaviour; (f) no stage evaluation: say what was checked for that and by whom (your scans and the driver's scan;
   the session's item K, including the three scratch copies it names) — only what a log shows.
9. `## 9. Evidence map` — the paths a reader needs, in a short list: the record, the module, the driver, the
   evidence folder's parts (section 3 below), and the commands that re-run the checks (the usage lines of the
   verifier and of the two focused drivers), each into a NEW destination.

Rules for the text (each sentence is checked against a log before it is written):
- A number, a time or a digest goes into the text only from an output you saw (yours) or from
  `P4/session_figures.txt` (the session's). Who did what is said by party ("the subagent", "the orchestrating
  session"); no blanket sentence about conduct ("no rule was broken", "everything was verified").
- "Kernel-checked by the pinned Lean" only of what `lake` or `lean` compiled without error in your own runs.
- "formalised": only of the checked proof of the commission's statement contract; never of the paper arguments, the
  arc location, the uniqueness remark or anything about x.
- Never call the nanoda check "independent" without saying of what; never present it as a third party's.
- Never state or suggest anything about reachability, a base anchor, a terminal pair, whether c★ = x or whether
  support arcs lie on one base curve beyond "remains open" in the commission's words; never say that a result is
  "nearer".
- Statements are quoted verbatim (by script) or described as "in words"; a paraphrase is never set as a statement.
- No commit hash of this milestone, no "pushed", no "tagged", no future tense about what the author will do. No
  path outside the repository, no agent id, no e-mail address, no file counts of the evidence folder (the README
  and the manifest carry those).
- Reading: beyond the earlier briefs' permissions you may read, in this phase, the reviewed note, sections 5.1 to
  5.5 of `docs/m2_plateau_mask_arcs_slide_failure_report.md` (the model for 6.3), `EV` and `REC`. Nothing else under
  `docs/`. The six Replay modules stay closed; no wildcard or directory in a content command under `TurmiteLean/`.

## 3. Task B — your staging tree (in scratch; nothing placed)
Prepare the files of YOUR work for the evidence folder, as a tree `A/stage_1/place/` holding them at their
repository-relative paths, and a map `A/stage_map_1.tsv` (one line per file: repository-relative path, TAB, the
absolute scratch source; byte copies, mode 644). Destinations:
- `EV/verify_parity_output.txt` (the byte copy of `A/record_parity_run.txt`);
- `EV/focused_f2_f3/` — the five files of `REC/focused_f2_f3/`, under their names; `EV/focused_f2_f3_run/` —
  `start.txt`, `end.txt` (your exit file) and `focused_run_output.txt` (the byte copy of `A/record_f2f3_run.txt`);
- `EV/focused/` — the five files of `REC/focused_top_right_cell/`, under their names (the new theorem's checks,
  recorded separately); `EV/focused_run/` — `start.txt`, `end.txt` and `focused_run_output.txt` (the byte copy of
  `A/record_trc_run.txt`);
- `EV/parity_run/` — `start.txt` and `end.txt` of run 1;
- everything else under `EV/subagent/`, in subfolders of your choice (`logs/`, `phase1/`, `driver_development/`,
  `controls/`, `runs_of_record/` or similar): your logs (clock, steps, conduct, failures); the preflight, status and
  baseline-check outputs of every phase; the build and compile logs; your conformance files and their outputs; your
  inventory file and its two outputs (the failed first run stays in, named as it is); the searches and your helper
  scripts; `make_driver.py`, the replacement list and the diffs against the model; the development run's output and
  ONE digest listing of `dev_evidence_1` in place of its files (the run of record holds the same bytes); the
  controls: the generator script, the preparation and results files and ONE digest listing of the control inputs in
  place of the tampered copies themselves; the Phase 3 tables, listings, comparison outputs and scripts.
- Never staged: anything under `A/private/`; any file that holds a name of an untracked file of the author (if a
  status output of yours holds one, leave the file out and say so).
- Naming: only `[A-Za-z0-9_.-]` in names; no destination ends in `.lean`, `.olean`, `.ilean` or `.ndjson` (append
  `.txt`); no link; no empty file unless it is evidence that an output was empty (say which). The report's text
  versions and this phase's files are added in the placement phase, not now.
Then `A/stage_1/MANIFEST.txt`: sha256, size, repository-relative path, source, one line per file; and a listing of
what you left out and why (`A/stage_1/left_out.txt`).

## Steps
0. Preflight, read-only: `date -u`; the digests of this brief, of `P4/session_figures.txt`, `P4/my_failures.txt` and
   `P4/replacement_passages.md` (given in my message; STOP if one differs); HEAD, branch, the status per rule 4
   (21 lines); nothing staged; the six frozen digests; a listing of `EV` (the fourteen files) and of the two
   destinations under `REC` (five files each).
1. Task A. Count the words outside section 5 and the longest line outside code blocks and tables.
2. Task B.
3. Check your text against your logs once more, sentence by sentence, and list in `A/final/claims_v1.txt` every
   number, time and digest of the text outside section 5 with the file it comes from.
4. State check, read-only: status (21 lines, unchanged), nothing staged, `diff --stat` empty, the six digests.

### STOP conditions
Rule 12 (a harness refusal: stop at once, no retry in any form). A digest of step 0 differs. The status shows an
entry that this brief does not expect.

## Hand-back 4 (final message; short)
First line `PHASE 4 COMPLETE: first version written; staging tree prepared; nothing placed` or `STOPPED: ...`. Then:
the text's path, words (outside section 5 and in all), lines, sha256; any section where you could not say what the
brief asks, and why; every figure of mine that you could not reconcile with your own logs (do not adjust: report);
YOUR FINDINGS ON SECTION 5, numbered, each with the line of `P4/replacement_passages.md` and the source line it rests
on (or "no finding" — and then say which sources you read for it); the staging tree (files, bytes, the folders, what
was left out); the state check; every failure, breach and harness display with its clock reading, with your three
counts (messages with more than one tool call; commands with a relative repository path; commands with a second
`cd`); whether your context was compacted; what you did NOT do.
