# Brief — M2: the south support side and a shared base curve — Phase 4 (the report's first version; your staging tree; nothing placed)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules 1
to 16) and the briefs of Phases 1b, 2 and 3 stay in force with the changes stated here. This brief is
`P4/brief_ssc_phase4.md`, `P4` = `/private/tmp/claude-501/s/287161708042/scratchpad/ssc_inputs_phase4` (read-only; it
also holds `session_figures.txt` and `my_failures.txt`). The commission wins over every brief. Nothing here
authorises a push, a tag, an amend, a change of any file in the repository, staging, a commit, a run of Lean, Lake,
a verifier or a driver, or any network use. **In this phase you write NOTHING into the repository and you start NO
Lean, Lake, verifier or driver process**: every file you make lies under `A`
(`/private/tmp/claude-501/s/287161708042/scratchpad/ssc`). ONE tool call per message, as before.

**Findings and decisions are TEXT.** Whatever you find wrong in a text or a figure of mine comes back in your
hand-back and in no file. If the harness refuses a tool call: stop, do not retry, do not rename, and hand back what
you have, with the refused content between `=====BEGIN <path>=====` and `=====END <path>=====` lines.

## 1. What stands after Phase 3
- Phase 3 is ACCEPTED. By your start and exit files, which I read, the five runs of record and the repository build
  each exited 0. By my own comparison the fourteen, five, five and five outputs are identical to their 1084a422
  blobs and to the working-tree files, and the new driver's five outputs are identical to your development run's
  (items F1 to F5 of `P4/session_figures.txt`). I have no finding on Phase 3.
- My script audit of your Phase 3 record: no message with more than one tool call, no command with a second `cd`.
  By my audit's test 6 commands name a repository path in relative form: the five run commands (the brief's stated
  exceptions) and one `echo` into your step log, stamped 00:32:33, which your hand-back does not list; the four
  comparison commands with the blob form, which your hand-back lists, are not matched by my test. Give your own
  counts from your logs in the report, and report the difference instead of adjusting.
- My state check after Phase 3 (00:38:39 GMT): HEAD is the baseline on the milestone branch; 21 status entries, the
  author's 17 and four of this milestone; nothing staged; the three baseline lists unchanged.
- The seven frozen files stay FROZEN at the digests of the Phase 3 brief's section 1 (rehashed by me at
  00:48:14 GMT: unchanged).
- `EV` (`REPO/docs/m2_south_support_side_shared_base_curve_evidence`) holds the fourteen outputs of run 1 and nothing
  else; it is NOT touched in this phase. `REC` (`/private/tmp/claude-501/s/287161708042/scratchpad/ssc_record`) holds
  the four destinations of runs 2 to 5, five files each; it is read-only for you from now on.
- Decisions of mine that the report states as the session's: item B2 of `P4/session_figures.txt`.

## 2. Task A — the report, first version (in scratch)
The commission's hand-back sentence: "Hand back the full commit and parent, added paths, both public names and exact
types, the proofs of the closing-move and component-agreement steps, kernel and control results, and preservation
totals. If a contract remains open, state the precise missing proposition and the strongest checked result." And its
section 4: "Use fresh sibling module paths, a verbatim record of this commission, one proof report and focused
evidence."

Write `A/final/main_text_v1.md` (create `A/final/`). It will be placed in a later phase as
`docs/m2_south_support_side_shared_base_curve_report.md`. Plain Markdown; lines of at most 118 characters outside
code blocks, tables and block quotations. Length: all ten sections together aim for 4,000 to 5,000 prose words, hard
limit 5,600 (count with a script; code blocks, tables and block quotations are not counted). Sections, in this
order, with these headings:

1. `## 1. Status` — six or seven sentences: what is now kernel-checked by the pinned Lean (TWO public theorems,
   their names and modules: contract A and contract B of the commission); that B applies A; that both are
   CONDITIONAL on their hypotheses and say nothing about whether a pair with those hypotheses exists; that with the
   existing public `topRight_cell_ne_first_contact` they are applied to that theorem's own cell in Lean examples
   written by the session before the modules existed (and in yours); that no contract of the commission remains
   open ("If a contract remains open, state the precise missing proposition and the strongest checked result." —
   say plainly that both public contracts are proved as the commission states them, or, if you see a difference
   between a proved statement and the commission's contract, state it here instead); what stays open, in the
   commission's words ("Existence of an actual equality pair, sharing for a prescribed upper contact, and the
   general same-side case remain open."); that the earlier PAPER premise δ(q★) = 1 of the previous report's section
   5 is now a kernel-checked theorem for every prescribed top-right cell (contract A), and that the paper corollary
   of that section is now a kernel-checked theorem (contract B) — say this only as far as the two statements carry
   it, clause by clause; that the work is one local commit on the branch (no hash: the report cannot hold the hash
   of the commit that adds it).
2. `## 2. Starting point` — the baseline commit and its sole parent, the toolchain, the branch (items A2 to A4 of
   `P4/session_figures.txt`); the commission's sources: `docs/m2_lower_row_separation_equality_case_report.md` §5
   (the commission's proof guide, "especially the premise left open at lines 262–287") and
   `docs/m2_rho_ge_four_reachability_anchor_audit.md:37` (the geometry); the commission's two sentences on the
   independent review, QUOTED ("The independent review accepts the lower-row theorem at
   1084a422924579ab3e9b03bb0c242cd0d50d0721, sole parent 487ffcd11f38bab625d25d65bd7c666d5d6701fd. It also traces
   the paper proof of δ⟨c★, south⟩ = 1 without slide failure."), with the plain statement that neither you nor the
   session has seen that review: it is known to both only through these two sentences; the verbatim record; the
   source snapshot: the seven new files with lines, bytes and sha256 (the two modules and the five driver files),
   as a table whose rows have the shape `` | `path` | lines | bytes | `sha256` | ``; no existing file changed.
3. `## 3. The two theorems and their contracts` — the two public names and their modules; for each, the hypotheses
   exactly and in order and the conclusion in one line; then the elaborated statements VERBATIM in ONE code block,
   copied by script from `REC/focused_south_support_side/plateau_south_support_side_theorem_statements.txt` (say
   that this is Lean's own print, with fully qualified names and proof terms printed). Then, in prose: the
   commission's abbreviations (t(i), F, Tᵢ, δ, TopRight), QUOTED from the commission by script (its displayed
   block), and how the statements write them out; then the commission's sentences on the contracts, one by one,
   each QUOTED and answered from the statements: "The public contract uses only the common return hypotheses and
   TopRight."; "Derive the single departure, mask membership and arc facts used by your proof."; "Keep ρ, the gap
   equality and the outcome of the +2 slide out of A's hypotheses."; "Additionally assume FirstSinglePass u v ρ and
   v = u + ρ + 2."; "Apply A inside B." (the line of the module); "Discharge support, persistence, lap membership
   and attachment in Lean."; "Both contracts must work without a failed slide or a lower bound on ρ."; "Check them
   with separately written Lean examples. Include an example that obtains the existing c★ from
   topRight_cell_ne_first_contact and applies both results to that very witness. This binds the label and the
   shared curve to the one-departure cell known to differ from every first-contact cell." (item C1 of the figures:
   the session's nine examples, example C3 the binding one; and your own conformance file, by your logs — say what
   each of the two files is and who wrote it when). Say that B's statement keeps the hypothesis `u < v` although
   the gap equality implies it (a decision of the session, item B2), and what the existential witnesses are
   (`∃ y b`: a cell and a side, in this order).
4. `## 4. Proof of contract A: the label at the south side` — the route against the four bullets of the commission's
   section 2, bullet by bullet, each QUOTED sentence followed by the line(s) of `SouthSide.lean` where it happens
   and the inherited declaration used (name, path, line, displayed by you now). One subsection per bullet:
   `### 4.1 One departure at the prescribed cell`, `### 4.2 Mask membership`, `### 4.3 The closing move and the
   two unchanged counters`, `### 4.4 The pairing of the two zero sides and the value at the literal south side`.
   Subsection 4.3 is the first half of the commission's "the proofs of the closing-move and component-agreement
   steps": give it IN FULL — the statement of
   each private helper involved, verbatim in a code block by script (`north_neighbour_absent`,
   `east_neighbour_absent`, `blank_return_cells_eq`, `closing_move_end_mem`, `move_endpoints_mem`,
   `no_move_crosses`, `countP_range_add_of_false`, `counters_eq_of_no_crossing`,
   `labelDifference_zero_of_counters_eq`, `labelDifference_zero_of_absent`), and for each the argument in two to
   four sentences: which moves of the half-open interval are covered by `succ_mem_walkFootprint` directly, why the
   LAST move (at time t(v) − 1) needs its own argument, what `blank_return_cells_eq` supplies for it, how
   `crossesAt` and `W_counters_eq_moves` turn the absence of a crossing move in the interval into the equality of the
   counter at the two returns, and how that equality becomes δ = 0 on the two named sides. Where the proof departs
   from the commission's route, say so plainly (for example an "equivalent checked argument", which the commission
   welcomes for the fourth bullet); if it does not, say that. Say where classical reasoning enters in this module
   (the `open Classical in` before `counters_eq_of_no_crossing` and each use of `Classical.byContradiction`), by
   line, and what each is used for.
5. `## 5. Proof of contract B: the shared base curve at v = u + ρ + 2` — the route against the first three bullets
   of the commission's section 3, in the same manner, with `SharedBaseCurve.lean`'s lines: `### 5.1 The lap on
   which q★ lies on the origin curve, and the attachment`, `### 5.2 The component agreement and the transfer of
   the connection`, `### 5.3 Mask membership of y, SinglePass, and the row of y`. Subsection 5.2 is the second
   half of the commission's "the proofs of the closing-move and component-agreement steps": give it IN FULL — the
   statements of
   `component_cell_unvisited`, `component_tile_agree` and `connection_transfer` verbatim in a code block by
   script, and the argument: what is shown for a cell incident to C★ that would be visited at u + k with k < ρ
   (which side has δ = 0 and why, which side has δ = 1 and why, how the two values put the cell in the mask —
   `changeMask_of_sides_ne` and the arc-entry helper — and what contradicts `zero_below`); how zero visits keep the
   tile (`not_exchanged_of_zero`, `tiling_lap_of_not`); the induction (on what, from where to where, and why "The
   agreement needed ends before the exchanges of lap r take effect." holds in the Lean statement: say exactly which
   tilings the helper compares); and `connected_iff_of_agree` with T = Tᵤ and T′ = Tᵣ, in which direction it is
   used. State that q★ = ⟨c★, Side.south⟩ is kept fixed throughout, and where r < j < v and j = r + 1 are derived.
6. `## 6. Scope of the result` — the commission's fourth bullet of section 3, sentence by sentence, each QUOTED:
   "Equality requires even ρ by gap_bound_parity." (the existing theorem, path and line; the session's example C8;
   yours if you have one); "At ρ = 4 it reads v = u + 6, and slide_requires_five already forces failure of the
   immediate slide in this special case." (path and line; the session's examples C7 and C9); "The witness y is
   existential at each pair satisfying the hypotheses."; "Existence of an actual equality pair, sharing for a
   prescribed upper contact, and the general same-side case remain open."; "Leave anchor and reachability audits
   for later." Add what the theorems do NOT say: nothing about a pair with v > u + ρ + 2; no identification of y
   with a named contact; no base anchor; nothing for the terminal ρ ≥ 4 question; no statement that a pair
   satisfying the hypotheses exists.
7. `## 7. Verification` — five short subsections:
   `### 7.1 Builds` (your explicit builds and compiles of the two modules in Phases 1 and 1b, the repository build
   of record of Phase 3: commands, times, exit statuses, job counts from your logs; that the repository's default
   build target does not include the new modules, which is why they are built explicitly — only what your logs
   show; warnings: none or which; the commission: "Build each new proof module explicitly and run the repository
   build serially on the M2."; say plainly that in the new driver's run of record Lake replayed the two modules,
   already built in Phase 1b, and that the driver then compiled each module file anew, item F3);
   `### 7.2 The statements against the contracts` (items B1, C1 to C5: fixed before the brief; the contracts in the
   commission's notation closed in an independently written Lean file; the printed types equal; the captured
   signatures equal the targets after the stated normalisation and are pinned byte for byte by the driver's W11;
   the docstring finding F1 and its correction; and your own conformance results, by your logs);
   `### 7.3 The focused driver` (the commission: "Follow the focused verification at 1084a422. Inventory every new
   proof-module declaration by defining module and exact kernel identity, including private and generated
   constants."; what the five files are, one or two lines each, and that the four program files were made from the
   four of `scripts/plateau_lower_row_separation/` by replacements; the run of record: start, end, exit, last line;
   the inventory: 39 = 2 public theorems + 23 private declarations + 14 generated auxiliaries, by module SouthSide
   27 and SharedBaseCurve 12, with a table of all 39 — index, kind, defining module, name, dependencies — made by
   script from the run of record's files, and where the kernel identities are; that every dependency is one of
   propext, Classical.choice and Quot.sound; "Exclude sorry, admit, new axioms, native_decide and unsafe proof
   shortcuts." — the source scan and what it excludes; the controls: how many, and that each behaved as required
   or was a "report" item, from your results file; items E1 to E3, with the three limits of E2 stated as what they
   are);
   `### 7.4 The exporter and nanoda check` (the commission: "Obtain an independent inventory from the compiled
   environment and reconcile it with the export roots. Export the dependency closure from an isolated snapshot of
   the final sources. Run pinned nanoda with the three-axiom policy (propext, Classical.choice, Quot.sound), the
   valid and negative controls, and a rejected proof-body mutation for each public target."; items D1 to D6, in
   your own words but with the figures as given; say exactly what kind of independence it has and has not; which
   inventory was obtained independently of which);
   `### 7.5 The four inherited drivers` (the commission's sentence and its table, QUOTED by script; the four runs,
   each once: start, end, exit, last line, line count; the fourteen, five, five and five outputs identical to their
   baseline blobs under `docs/m2_lower_row_separation_equality_case_evidence/` at its root, `focused_f2_f3/`,
   `focused_top_right_cell/` and `focused/`, by your comparison and by the session's, items F1 to F3; what else run
   1 wrote, item F4; how the runs were started and their times, item F5; the destinations: the verifier wrote into
   the new evidence folder, the focused drivers into a scratch parent because each refuses a destination beneath a
   `docs/` directory whose name ends in `_evidence`, and copies are placed in the evidence folder with their
   digests; the new theorems' own evidence is `focused/` (the new driver's run of record) and `nanoda/` (the
   session's export-and-check), named apart from the four inherited runs).
8. `## 8. Preservation` — the three baseline lists and that every check found them unchanged (item G, and your own
   `shasum -c` runs): 9,982 inherited tracked paths, among them 822 Lean sources and 1,321 paths under `docs/m6_*`,
   the frozen M6 files, the toolchain file and every prior report and evidence file; 9,261 files in 113 archive
   directories; no path added inside an inherited archive; the author's 1,514 untracked files, count and digest
   only. What is new: the record, the two modules, the five driver files, the evidence folder, this report. The
   comparison of the COMMIT's tree with 1084a422 by path, mode and blob can only be made after the commit: say that
   it is the session's check after the commit, reported to the author, and that this report cannot contain it; the
   last recheck of the private baseline before the commit is recorded in the evidence folder
   (`orchestrator_checks/`), not here.
9. `## 9. Limits, failures and unverified claims` — by party and exhaustively from the logs: (a) the commission's
   obligations: go through its sections 1 to 4 and say for each obligation whether it is met, and by what; where
   one is met in another form than the commission's words, say so (the focused runs of record in a scratch parent
   with copies placed; a focused driver directory under `scripts/` counted among the "focused evidence"; the helper
   of the arc-entry value proved privately in each module); the open questions in the commission's words; (b) what
   the driver does not establish (your own list, and the three limits of item E2); (c) the nanoda check's standing
   (the heading of item D); (d) your own breaches and failures of ALL phases with counts from your logs (item H
   gives the session's counts: compare, and report a difference instead of adjusting), and the session's own list
   by reference to `process/my_failures.txt` with its item count; (e) what nobody verified: the proofs of inherited
   theorems were not re-read (they are kernel-checked through the build and re-checked by nanoda as dependencies);
   the independent review that the commission cites was seen by neither party; executable behaviour; (f) no stage
   evaluation: say what was checked for that and by whom — only what a log shows.
10. `## 10. Evidence map` — the paths a reader needs, in a short list: the record, the two modules, the driver, the
   evidence folder's parts (section 3 below), and the commands that re-run the checks (the usage lines of the
   verifier and of the four focused drivers), each into a NEW destination.

Rules for the text (each sentence is checked against a log or a source line before it is written):
- A number, a time or a digest goes into the text only from an output you saw (yours) or from
  `P4/session_figures.txt` (the session's). Who did what is said by party ("the subagent", "the orchestrating
  session"); no blanket sentence about conduct ("no rule was broken", "everything was verified").
- "Kernel-checked by the pinned Lean" only of what `lake` or `lean` compiled without error in your own runs: the two
  public theorems, their private helpers and the generated auxiliaries. "Checked by nanoda" only by the session's
  figures.
- Never a sentence saying or implying that a pair with v = u + ρ + 2 exists, that a pair reachable from blank was
  exhibited or excluded, that sharing holds or fails at a pair with v > u + ρ + 2, or that anything follows for a
  base anchor, for the terminal ρ ≥ 4 question, for a prescribed upper contact or for the same-side case; never say
  that a result is "nearer".
- Never call the nanoda check "independent" without saying of what; never present it as a third party's.
- Statements are quoted verbatim (by script) or described as "in words"; a paraphrase is never set as a statement.
  A quotation outside a code block is TAGGED: `«text»[C:<n>]` or `«text»[C:<n>-<m>]` for the commission, where the
  numbers are lines of the verbatim record `docs/m2_south_support_side_shared_base_curve_instruction_verbatim.md`
  (73 lines; the commission is its lines 12 to 73), and `«text»[M2:<repository path>:<n>]` or
  `«text»[M2:<path>:<n>-<m>]` for a file of the repository (a document, a Lean file, a script). The text between the
  guillemets, white space collapsed, must occur in the named line or lines (joined by single spaces). I check every
  tag with a script of my own that shares no code with yours. Check them yourself with a quotation-check script over
  the whole text and keep its output as `A/final/quote_check_main_text_v1_out.txt`. Every citation of a declaration
  by `path:line` (a name followed by its file and line) is checked by a second script of yours (the cited line holds
  the cited name); keep its output as `A/final/cite_check_main_text_v1_out.txt`.
- No commit hash of this milestone, no "pushed", no "tagged", no future tense about what the author will do. No
  path outside the repository, no agent id, no e-mail address, no file counts of the evidence folder (the README
  and the manifest carry those).
- In prose use c★ (the theorems' `c`), q★ = ⟨c★, south⟩, y, b, r = u + ρ and j as the commission does; where a
  quoted Lean line binds a variable under another name, say so once.
- Reading: beyond the earlier briefs' permissions you may read, in this phase, sections 7 to 10 of
  `docs/m2_lower_row_separation_equality_case_report.md` (the model for sections 7 to 10 here), `EV` and `REC`.
  Nothing else under `docs/` beyond the earlier lists. The six Replay modules stay closed; no wildcard or directory
  in a content command under `TurmiteLean/`.

## 3. Task B — your staging tree (in scratch; nothing placed)
Prepare the files of YOUR work for the evidence folder, as a tree `A/stage_1/place/` holding them at their
repository-relative paths, and a map `A/stage_map_1.tsv` (one line per file: repository-relative path, TAB, the
absolute scratch source; byte copies, mode 644). `EV` = `docs/m2_south_support_side_shared_base_curve_evidence`.
Destinations:
- `EV/verify_parity_output.txt` (the byte copy of `A/record_parity_run.txt`); `EV/parity_run/` — `start.txt` and
  `end.txt` (your exit file) of run 1;
- `EV/focused_f2_f3/` — the five files of `REC/focused_f2_f3/`, under their names; `EV/focused_f2_f3_run/` —
  `start.txt`, `end.txt` and `focused_run_output.txt` (the byte copy of `A/record_f2f3_run.txt`);
- `EV/focused_top_right_cell/` and `EV/focused_top_right_cell_run/` — likewise from `REC/focused_top_right_cell/`
  and `A/record_trc_*`;
- `EV/focused_lower_row_separation/` and `EV/focused_lower_row_separation_run/` — likewise from
  `REC/focused_lower_row_separation/` and `A/record_lrs_*`;
- `EV/focused/` — the five files of `REC/focused_south_support_side/`, under their names (the new theorems' checks,
  recorded separately); `EV/focused_run/` — `start.txt`, `end.txt` and `focused_run_output.txt` (the byte copy of
  `A/record_ssc_run.txt`);
- `EV/repository_build_run/` — `start.txt`, `end.txt` and `build_output.txt` (the byte copy of
  `A/record_build_run.txt`);
- `EV/subagent/phase1b/inventory_out_2.txt` — the output of your Phase 1b inventory (`A/inventory_out_2.txt`),
  under exactly this path: the session's nanoda README cites it;
- everything else under `EV/subagent/`, in subfolders of your choice (`logs/`, `phase1/`, `phase1b/`,
  `driver_development/`, `controls/`, `runs_of_record/`, `phase4/` or similar): your logs (clock, steps, conduct,
  failures); the preflight, status and baseline-check outputs of every phase; the build and compile logs; your
  conformance files and their outputs; your inventory file and its outputs; your scans and helper scripts;
  `make_driver.py`, the replacement table and the diffs against the model (the failed first diff file stays in,
  named as it is); the development run's output and ONE digest listing of `dev_evidence_1` in place of its files
  (the run of record holds the same bytes); the controls: the generator script, the commands and results files and
  ONE digest listing of the control inputs in place of the tampered copies themselves; the Phase 3 tables,
  listings, comparison outputs and scripts.
- The full listings of your `shasum -c` runs over the tracked list are NOT placed. Place instead, beside where each
  would lie, one summary file for each (the listing's name with `_summary` before `.txt`), written by one script:
  the command as run, its start and end from your clock, the number of lines, the number of lines ending in
  `: OK`, the number of other lines, and the sha256 and size of the full listing.
- Never staged: anything under `A/private/`; any file that holds a name of an untracked file of the author (if a
  status output of yours holds one, leave the file out and say so).
- Naming: only `[A-Za-z0-9_.-]` in names; no destination ends in `.lean`, `.olean`, `.ilean` or `.ndjson` (append
  `.txt`); no link; no empty file unless it is evidence that an output was empty (say which). The report's text
  versions and its checks are added in a later phase, not now. Your four log files are copied LAST, each closed by
  one line that says that the placed copy ends there, with the clock reading.
Then `A/stage_1/MANIFEST.txt`: sha256, size, repository-relative path, source, one line per file, the fields
separated by two spaces; and a listing of what you left out and why (`A/stage_1/left_out.txt`).

## Steps
0. Preflight, read-only: `date -u`; the digests of this brief and of the two other files of `P4` (given in my
   message; STOP if one differs); HEAD, branch, the status per rule 4 (21 lines); nothing staged; the seven frozen
   digests; a listing of `EV` (the fourteen files) and of the four destinations under `REC` (five files each).
1. Read `P4/session_figures.txt` and `P4/my_failures.txt` in full. Every figure of mine that you cannot reconcile
   with your own logs is a finding: report it, do not adjust.
2. Task A. Count the prose words and the longest line outside code blocks, tables and block quotations. Run your
   quotation check and your citation check.
3. Check your text against your logs once more, sentence by sentence, and list in `A/final/claims_v1.txt` every
   number, time and digest of the text with the file it comes from.
4. Task B, the logs last.
5. State check, read-only: status (21 lines, unchanged), nothing staged, `diff --stat` empty, the seven digests.

### STOP conditions
Rule 12 (a harness refusal: stop at once, no retry in any form). A digest of step 0 differs. The status shows an
entry that this brief does not expect.

## Hand-back 4 (final message; short)
First line `PHASE 4 COMPLETE: first version written; staging tree prepared; nothing placed` or `STOPPED: ...`. Then:
the text's path, prose words, lines, sha256; any section where you could not say what the brief asks, and why; any
place where a proved statement or the proof departs from the commission's words; every figure of mine that you
could not reconcile with your own logs (do not adjust: report); the staging tree (files, bytes, the folders, what
was left out); the state check; every failure, breach and harness display with its clock reading, with your three
counts (messages with more than one tool call; commands with a relative repository path; commands with a second
`cd`); whether your context was compacted; what you did NOT do.
