# Brief — M2: F2 and F3 in Lean — Phase 4 (the report's first version and your staging tree; nothing placed)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules 1
to 16) and the briefs of Phases 2 to 3 stay in force with the changes stated here. This brief is
`P4/brief_psf_phase4.md`, `P4` = `SP/psf_inputs_phase4` (read-only; it also holds `session_figures.txt` and
`my_failures.txt`). The commission wins over every brief. Nothing here authorises a push, a tag, an amend, a change
of any file in the repository, staging, a commit, or any network use. **In this phase you write NOTHING into the
repository**: every file you make lies under `A`.

## 1. What stands after Phase 3
- Phase 3 is accepted. My script audit of your record (20 tool calls from my send stamp) confirms: no message with
  more than one tool call, no error-flagged result, no command without the leading `cd`, none with a second `cd`, no
  git mutation, no network command. My own checks of your two runs are items F1 to F3 of `P4/session_figures.txt`
  (14 of 14 outputs identical both ways; the run output equal to the reviewed repair's; the five focused files
  identical to your development run 3); my state check: 21 entries, nothing staged, all baseline files unchanged.
- The seven new files stay FROZEN at the digests of the Phase 3 brief. The evidence directory holds the fourteen
  outputs and `focused/` (five files): do not touch it in this phase.

## 2. Task A — the report, first version (in scratch)
The commission: "Use fresh paths for the issued prompt, concise proof report, commands, logs and manifest. Record the
exact source snapshot and the actual results, including any failed or incomplete obligation." and "Give the public
theorems descriptive names and map those names to §B9 in the report." and, of the hand-back, "public theorem names
and exact hypotheses, kernel and independent-check results, the inherited output comparison, and preservation status.
Disclose any unverified claim."

Write `A/final/main_text_v1.md` (create `A/final/`). It will be placed in a later phase as
`docs/m2_plateau_mask_arcs_slide_failure_report.md`. CONCISE: aim for 1,800 to 2,200 words; hard limit 2,600 words by
`wc -w` of the whole file (tables and code blocks included). Plain Markdown, lines of at most 118 characters outside
code blocks and tables. Sections, in this order, with these headings:

1. `## 1. Status` — three or four sentences: what is now kernel-checked (three theorems, their names), that they are
   CONDITIONAL local results, what stays open (whether any collision exists; odd blank-return injectivity;
   determination), what is left for a later commission (the component K obstruction; the shared-anchor-E audit; B5
   and B7 stay as reviewed), and that the work is one local commit on the branch (no hash: the report cannot hold
   the hash of the commit that adds it).
2. `## 2. Starting point` — the accepted commit and its parent, the review gate (items A1, A2), the toolchain, the
   branch, the source snapshot: the seven new files with bytes and sha256; no existing file changed.
3. `## 3. The three theorems and their B9 items` — a table: B9 item | public name | module | hypotheses (exactly,
   in order) | conclusion in one line; then the three elaborated statements VERBATIM in one code block, copied by
   script from `EV/focused/plateau_slide_failure_theorem_statements.txt` (say that this is Lean's own print with
   fully qualified names). Say which return each quantity is taken at (both differences at the ORIGINAL returns u
   and v; the absolute label at u; the mate in the tiling at u + k; both decision domains at the base return u; the
   same original mask in both directions) and what each statement does NOT assume (F2: no order between u and v, no
   failed slide; F3 order-free: no comparison of u and v; F3 ordered: no ρ and no `FirstSinglePass` in the
   statement). The report's F1 is the private helper `companion_history_label`: give its statement and say that it
   is private (not part of the public surface).
4. `## 4. Proofs` — the route of each proof in a few lines, naming the inherited declarations used (the module
   docstrings have them); the three private helpers and why each exists; where a proof departs from the commission's
   route (your Phase 1 hand-back: none; at ρ = 3 the avoidance of Γ at u + 2 comes from
   `returnMask_off_origin_curves`): say it plainly.
5. `## 5. Verification` — five short subsections:
   `### 5.1 Builds` (the explicit builds and compiles of the two modules; the repository build; times and exit
   statuses from your logs; warnings: none or which);
   `### 5.2 Statements against the contract` (items B1, C1 to C3: fixed before the brief; closed verbatim; printed
   types equal; the captured signatures equal the targets after the stated normalisation; W11 pins them);
   `### 5.3 The focused driver` (what the five files are, in one or two lines each; the run of record: start, end,
   exit, last line; the inventory by defining module: 18 = 3 public theorems + 3 private helpers + 12 generated
   auxiliaries, MaskArcs 11, SlideFailure 7, with a table of all 18 — index, kind, module, short name, dependencies
   — from the run of record's files; only the three foundations occur; the kernel identities are in the stream; the
   controls: how many invocations in each of the three rounds and that each behaved as required; and item E1: the
   session's first sample found the first checker too loose in the places named there, which led to Phases 2b and
   2c — state this as what happened, by party);
   `### 5.4 The exporter and nanoda check` (items D1 to D6, in your own words but with the figures as given; say
   exactly what kind of independence it has and has not);
   `### 5.5 The accepted verifier` (your run: start, end, exit, last line, line count; the fourteen outputs identical
   to the reviewed repair evidence, by your comparison and by the session's, item F1; the independent inventory line
   verbatim with its line number and where it stands; what else the run wrote, item F2; the verifier and its drivers
   are byte-identical to the accepted commit).
6. `## 6. Preservation` — the three baseline lists and that every check found them unchanged (item G, and your own
   `shasum -c` runs); no existing Lean source, statement, script, toolchain or dependency file changed; the frozen
   M6 files and the earlier reports and evidence are among the unchanged tracked files (say how that follows: the
   lists cover every tracked file); what is new: the record, the two modules, the five driver files, the evidence
   folder, this report. The comparison of the COMMIT's tree with the parent tree (blob identity of every inherited
   path) can only be made after the commit: say that it is the session's check after the commit, reported to the
   author, and that this report cannot contain it; the last recheck of the author-owned untracked digest before the
   commit is recorded in the evidence folder (`orchestrator_checks/`), not here.
7. `## 7. Limits, failures and unverified claims` — by party and exhaustively from the logs: (a) what the driver
   does not establish (your own list from Phase 2b, and item E3); (b) the nanoda check's standing (item D heading);
   (c) the harness refusal of Phase 1 (item I: what was refused, that neither party retried it or ran a substitute,
   how its question was settled, which steps were therefore not run and what replaced them); (d) your own breaches
   and failures with counts from your logs (messages with two tool calls, relative paths, the tool error, the table
   loop error of Phase 3), and the session's own list by reference to `process/my_failures.txt` with its item
   count; (e) what nobody verified: the proofs of inherited theorems were not re-read (they are kernel-checked
   through the build and re-checked by nanoda as dependencies); executable behaviour; anything in B5 to B8; (f) no
   stage evaluation anywhere: say what was checked for that and by whom (your scripts and probes; the session's
   item K) — only what a log shows.
8. `## 8. Evidence map` — the paths a reader needs, in a short list: the record, the modules, the driver, the
   evidence folder's parts (the fourteen outputs and `verify_parity_output.txt`; `focused/` and
   `focused_verify_output.txt`; `nanoda/`; `orchestrator_checks/`; `process/`; `subagent/`), and the two commands
   that re-run the checks (the driver's usage line; the verifier's usage line), each into a NEW destination.

Rules for the text (each sentence is checked against a log before it is written):
- A number, a time or a digest goes into the text only from an output you saw (yours) or from `P4/session_figures.txt`
  (the session's). Who did what is said by party ("the subagent", "the orchestrating session"); no blanket sentence
  about conduct ("no rule was broken", "everything was verified").
- "Kernel-checked by the pinned Lean" only of what `lake`/`lean` compiled without error in your own runs.
- Never call the nanoda check "independent" without saying of what; never present it as a third party's.
- Never state or suggest that a collision exists or does not exist, that injectivity or determination is nearer, or
  anything about the component K or the anchor E beyond "left for a later commission".
- Statements are quoted verbatim (by script) or described as "in words"; a paraphrase is never set as a statement.
- No commit hash of this milestone, no "pushed", no "tagged", no future tense about what the author will do.
- Do not read anything under `docs/` beyond rule 8, the fourteen outputs and `focused/` of `EV`, and the files the
  earlier briefs named.

## 3. Task B — your staging tree (in scratch; nothing placed)
Prepare the files of YOUR work for the evidence folder, as a tree `A/stage_1/place/` holding them at their
repository-relative paths, and a map `A/stage_map_1.tsv` (one line per file: repository-relative path, TAB, the
scratch source; byte copies, mode 644). Destinations:
- `EV/verify_parity_output.txt` (the byte copy of `A/verify_parity_run.txt`) and `EV/focused_verify_output.txt` (the
  byte copy of `A/focused_record_run.txt`);
- everything else under `EV/subagent/`, in subfolders of your choice (`logs/`, `phase1/`, `driver_development/`,
  `controls/`, `runs_of_record/` or similar): your four logs; the preflight, status and baseline-check outputs of
  every phase; the build and compile logs; your conformance files; the searches and your helper scripts; the three
  development runs' outputs (`dev_run_1.txt` to `dev_run_3.txt`) and ONE digest listing of the three
  `dev_evidence_*` folders in place of their files (the run of record holds the same bytes); for each of the three
  control rounds the generator script, `inputs.txt`, `results.txt` and one digest listing of the control inputs in
  place of the tampered copies themselves; the kept first versions of `check_outputs.py` and of the shell script
  and the diffs; the inventory listing; `lake_build.txt`; the files of Phase 3 (`p3_*`, the start and exit files);
  the Phase 3 files that the failed table loop wrote stay in, named as they are.
- Naming: only `[A-Za-z0-9_.-]` in names; no destination ends in `.lean`, `.olean`, `.ilean` or `.ndjson` (append
  `.txt`); no link; no empty file unless it is evidence that an output was empty (say which). The report's text
  versions and this phase's files are added in the placement phase, not now.
Then `A/stage_1/MANIFEST.txt`: sha256, size, repository-relative path, source, one line per file; and a listing of
what you left out and why (`A/stage_1/left_out.txt`).

## Steps
0. Preflight, read-only: `date -u`; the digest of this brief and of `P4/session_figures.txt` (given in my message);
   HEAD, branch, unfiltered status (21 entries); the seven frozen digests; a listing of `EV` (fourteen files and
   `focused`).
1. Task A. Count the words (`wc -w`) and the longest line outside code blocks and tables.
2. Task B.
3. Check your text against your logs once more, sentence by sentence, and list in `A/final/claims_v1.txt` every
   number, time and digest of the text with the file it comes from.
4. State check, read-only: status (21 entries, unchanged), nothing staged, `diff --stat` empty, the seven digests.

## Hand-back 4 (final message; short)
First line `PHASE 4 COMPLETE: first version written; staging tree prepared; nothing placed` or `STOPPED: ...`. Then:
the text's path, words, lines, sha256; any section where you could not say what the brief asks, and why; every
figure of mine that you could not reconcile with your own logs (do not adjust: report); the staging tree (files,
bytes, the folders, what was left out); the state check; every failure, breach and harness display with its clock
reading, with your three counts; whether your context was compacted; what you did NOT do.
