# Brief — M2: first-contact visit counts and sharing at v = u + ρ + 3 — Phase 4 (the report's first version; your staging tree; nothing placed)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules 1
to 16), my messages of Phases 1b and 1c and the briefs of Phases 2 and 3 stay in force with the changes stated here.
This brief is `P4/brief_fcv_phase4.md`, `P4` = `/private/tmp/claude-501/s/287161708042/scratchpad/fcv_inputs_phase4`
(read-only; it also holds `session_figures.txt` and `my_failures.txt`). The commission wins over every brief. Nothing
here authorises a push, a tag, an amend, a change of any file in the repository, staging, a commit, a run of Lean,
Lake, a verifier or a driver, or any network use. **In this phase you write NOTHING into the repository and you start
NO Lean, Lake, verifier or driver process**: every file you make lies under `A`
(`/private/tmp/claude-501/s/287161708042/scratchpad/fcv`). ONE tool call per message, as before.

**Findings and decisions are TEXT.** Whatever you find wrong in a text or a figure of mine comes back in your
hand-back and in no file. If the harness refuses a tool call: stop, do not retry, do not rename, and hand back what
you have, with the refused content between `=====BEGIN <path>=====` and `=====END <path>=====` lines.

## 1. What stands after Phase 3
Every clock time in this brief is GMT on 2026-12-09.
- Phase 3 is ACCEPTED. By your start and exit files, which I read, the six runs of record and the repository build
  each exited 0. By my own comparison the fourteen and the four times five outputs are identical to their 91357a8b
  blobs and to the working-tree files, and the new driver's five outputs are identical to your development run's
  (items F1 to F3 of `P4/session_figures.txt`). I have no finding on Phase 3.
- What Phase 3 showed, and what the report must say plainly (items F3, F4 and F6): in the six runs and in the
  repository build Lake compiled NOTHING. Every Lake job in them was a replay of build products that existed before:
  in the repository those of your Phase 1c (the two modules' compiled files are of 17:30:18 and 17:30:28), in `CK`
  my copy of the repository's build directory. The fresh compilations inside the runs are the scripts' own
  `lake env lean` calls. The accepted verifier's `toolchain.txt` has another format than the focused drivers' (159
  against 106 bytes); each is identical to its baseline blob.
- My script audit of your Phase 3 record: no message with more than one tool call, no command with a second `cd`,
  ONE compaction mark (stamped 17:59:30, between your launch of run 1 and its notice; your hand-back reports one
  compaction there). By my audit's test 8 commands name a repository path in relative form: the launch of run 1, the
  five launches of the focused drivers and two text entries into your step log (stamped 18:04:20 and 18:09:31),
  which your hand-back does not count; the six commands with a git object name and the `shasum -c` of step 16, which
  your hand-back lists, are not matched by my test. Give your own counts from your logs in the report, and report
  the difference instead of adjusting.
- My state check after Phase 3 (18:14:54): HEAD is the baseline on the milestone branch; 20 status entries, the
  author's 17 and three of this milestone; nothing staged; the three baseline lists unchanged.
- After your hand-back I compared the compiled files of the two modules in the repository with those of my fresh
  build of the snapshot, constant by constant (item D7): 42 of 42 and 22 of 22 identical.
- The seven frozen files stay FROZEN at the digests of the Phase 3 brief's section 1 (rehashed by me at
  18:23:24: unchanged).
- `CK` (`/private/tmp/claude-501/s/287161708042/scratchpad/fcv_checkout`) holds, in
  `docs/m2_first_contact_visit_count_parity_outputs`, the fourteen outputs of run 1; `REC`
  (`/private/tmp/claude-501/s/287161708042/scratchpad/fcv_record`) holds the five destinations of runs 2 to 6, five
  files each. Both are read-only for you from now on. The repository holds NO evidence folder yet.
- Decisions of mine that the report states as the session's: item B2 of `P4/session_figures.txt`.

## 2. Task A — the report, first version (in scratch)
The commission's hand-back sentences: "Hand back the commit, parent, public names and exact types, proof and control results, the count refinement and preservation totals."
"Name any remaining proof obligation precisely." Its second
paragraph: "Record the refinement in the new report. The full strict-gap question stays open." And its section 3:
"Add fresh sibling proof-module paths, the verbatim commission, one report and focused evidence."

Write `A/final/main_text_v1.md` (create `A/final/`). It will be placed in a later phase as
`docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md`. Plain Markdown; lines of at most 118 characters
outside code blocks, tables and block quotations. Length: all ten sections together aim for 4,500 to 5,800 prose
words, hard limit 6,400 (count with a script; code blocks, tables and block quotations are not counted). Sections, in
this order, with these headings:

1. `## 1. Status` — seven to nine sentences: what is now kernel-checked by the pinned Lean (EIGHT public theorems,
   their names and modules: five on the visit count in `VisitCount`, three on the shortest strict gap in
   `ShortestGap`); which of them apply which (say only what the sources show); that all eight are CONDITIONAL on
   their hypotheses and say nothing about whether a pair with those hypotheses exists; that with the existing public
   `topRight_cell_ne_first_contact` the three shortest-gap theorems are applied to that theorem's own cell in a
   Lean example of the session's conformance file (item C1 of the figures says when that file was written and what
   the session changed in it afterwards: say exactly that, no more) and in yours; whether a proof obligation of the
   commission remains ("Name any remaining proof obligation precisely."
   — say plainly that every statement the commission asks for is proved as fixed, or, if you see a difference between
   a proved statement and the commission's words, state it here instead); the count refinement in one sentence (at
   v = u + ρ + 4 the later counts of an unexchanged first-contact cell are exactly 1, 2, 1); what stays open, in the
   commission's words ("The full strict-gap question stays open.");
   which PAPER deductions of the audit `docs/m2_larger_gap_first_contact_shared_curve_audit.md` are now kernel-checked
   theorems and which are not — clause by clause, only as far as the eight statements carry it; that the work is one
   local commit on the branch (no hash: the report cannot hold the hash of the commit that adds it).
2. `## 2. Starting point` — the baseline commit and its sole parent, the toolchain, the branch (items A2 to A4 of
   `P4/session_figures.txt`); the commission's source: `docs/m2_larger_gap_first_contact_shared_curve_audit.md`, its
   section 6 and its line 92; the commission's sentences on the independent review, QUOTED
   ("The independent review accepts the pairwise visit criterion and the shortest strict-gap classification in docs/m2_larger_gap_first_contact_shared_curve_audit.md as paper deductions." "It found a further constraint at line 92 from stageH1."),
   with the plain statement that neither you nor the session has seen that review: it is known to both only through
   these sentences; the verbatim record; the source snapshot: the seven new files with lines, bytes and sha256 (the
   two modules and the five driver files), as a table whose rows have the shape
   `` | `path` | lines | bytes | `sha256` | ``; no existing file changed.
3. `## 3. The eight theorems and their contracts` — the eight public names and their modules; for each, the
   hypotheses exactly and in order and the conclusion in one line; then the elaborated statements VERBATIM in ONE
   code block, copied by script from
   `REC/focused_first_contact_visit_count/plateau_first_contact_visit_count_theorem_statements.txt` (say that this is
   Lean's own print, with fully qualified names and proof terms printed). Then, in prose: the commission's notation
   (r, σₘ, Tₘ, Γₘ, δ, cₘ(y), S(y), t(i), c★, q★, Shares), QUOTED from the commission by script, and how the
   statements write it out — in particular how S(y) is written (the sum over offsets in
   `List.range (v - (u + ρ + 1))`, without a definition of its own: a decision of the session, item B2; the
   commission: "A sum over offsets in List.range (v - (r + 1)) is equivalent.")
   and how Shares is written out in each of the two statements that hold it. Then the commission's sentences on the
   contracts, one by one, each QUOTED and answered from the statements:
   "Prove for every such y that S(y) > 0, and that S(y) % 4 equals 2 if Exchanged σᵣ y and 0 otherwise."
   "In particular, an unexchanged contact needs at least four further visits counted with multiplicity."
   "Keep y fixed as the contact supplied in the statement."
   the two bullets of its lines 14 to 16 (the consequence at v = r + 3 and the one at v = r + 4);
   "Use the same membership, maximum-row and maximum-column-on-that-row conjunction as the accepted public theorems at 45687bc3."
   (how the conjunction was compared: item C6); "Publish a Lean theorem equivalent to Shares ↔ OnGamma σᵣ₊₁ q★. Check the complementary statement ¬ Shares ↔ OnGamma σᵣ₊₂ q★."
   "Derive the exclusive alternatives for q★."
   "Use no hypothesis about the +2 slide, the history label at q★, an exchange on its curve, or a preselected sharing contact."
   "Keep the new public statements usable independently of the paper chronology."
   "Check the contracts with separately written Lean examples, including the prescribed c★ from topRight_cell_ne_first_contact." (item C1
   of the figures: the session's examples, which one binds the cell of `topRight_cell_ne_first_contact`; and your own
   conformance file, by your logs — say what each of the two files is and who wrote it when). Say which hypotheses a
   statement keeps although others imply them, if any (only what the statements show).
4. `## 4. Proof of the count law and of its two short-gap consequences` — the route against the commission's lines
   11 and 18, sentence by sentence, each QUOTED sentence followed by the line(s) of `VisitCount.lean` where it
   happens and the inherited declaration used (name, path, line, displayed by you now). Subsections:
   `### 4.1 The total increment at a mask cell`
   ("Derive the law from lapIter_succ', lapSymbols, field_eq_toggle, flip0, zero_below and exchanged_single_iff." "At a mask cell the total increment from u to v is 1 modulo 4 for an even starting symbol and 3 modulo 4 for an odd one.");
   `### 4.2 The residue of the later visits` ("Remove the single visit on r.");
   `### 4.3 Strict positivity`
   ("For strict positivity use a support side of this y, the constancy of its history off the origin curves and labelDifference_zero_on_gamma through r." "A residue of zero alone allows an empty tail.");
   `### 4.4 The two short-gap consequences` (the commission's line 18, sentence by sentence:
   "Use stageH1 (Parity/Returns.lean:179), the definition of H1 (Parity/Realisation.lean:36), and the actual symbol update." "An unexchanged singleton starts even and leaves an odd symbol at r + 1."
   "A lap entering with an odd symbol can contribute at most one visit."
   "With two remaining laps the sum is at most three."
   "With three remaining laps it must be four."
   "If the first count were zero, the second lap would still enter odd."
   "If the first two counts were one each, the third would enter odd.").
   For each private helper involved give its statement verbatim in a code block by script and the argument in two to
   four sentences. Where the proof departs from the commission's route, say so plainly; if it does not, say that.
   Say where classical reasoning enters in this module (each `Classical.byContradiction`), by line, and what each is
   used for; and what the one `decide` of the module ranges over.
5. `## 5. Proof of the shortest strict-gap equivalence` — the route against the commission's lines 29 and 31, in the
   same manner, with `ShortestGap.lean`'s lines:
   `### 5.1 From the next lap to a shared curve`
   ("For the implication from next-lap membership, reuse the reasoning in TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:153–253 and the public south-side and lower-row theorems." "Supply the attachment and transfer its connection from Tᵣ to Tᵤ under whole-component tile agreement."
   "The equality-case theorem itself takes v = r + 2."
   "Private helpers in frozen modules are proof guides." —
   say which six private helpers are proved again with statement and proof unchanged, where each stands in
   `SharedBaseCurve.lean` (item C7 gives the session's byte comparison), and where the new helper drops the gap
   equality);
   `### 5.2 From a shared curve to the next lap`
   ("For the reverse implication, the visit-count result above gives exchange at r for the sharing contact y."
   "Its support side b is off Γᵣ and the other arc is traversed."
   "Use the flip law and history-label constancy to identify the earlier label at b with natParity (r + 1)."
   "The base connection gives the same earlier label at q★."
   "The first later lap carrying q★ has the parity of that label by gamma_label and historyParity_blank_const_off_gamma."
   "Only r + 1 and r + 2 lie strictly between r and v."
   "Justify each time index and tiling." — for EACH label read in the
   proof say at which return index and under which certificate or tiling it is read, with the line);
   `### 5.3 Exclusivity and the complementary statement`
   ("For exclusivity one may use the parity update at the fixed half-edge over these two laps, or its one-departure argument."
   — say which of the two the module uses; how the complementary statement follows; what its three `decide` steps
   range over; "An alternative proof of the exact contracts is welcome."
   — say whether and where the proof is such an alternative).
   State that q★ = ⟨c★, Side.south⟩ is kept fixed throughout and that ρ is odd at this gap, and from what (not from
   `gap_bound_parity`: the session's first brief said so wrongly, item 6 of `P4/my_failures.txt`).
6. `## 6. The count refinement and the scope of the result` — first the refinement that the commission asks the
   report to record: "This removes (0,2,2) and (1,1,2) from the count-only list at line 92 of the paper audit."
   "Give this as a necessary local condition."
   "The three failure triples in its table describe first-visit, first-exchange and sweep laps and are a different classification."
   Quote line 92 of the audit with a tag, say exactly which theorem removes which triple and under which
   hypotheses (the theorem speaks of ANY first-contact cell that the lap u + ρ does not exchange; the audit's list is
   for a cell of the base curve in one of its triples of laps: say how the two relate and do not claim more), and
   that it is a necessary local condition: it does not show that such a cell or such a pair exists. Say the same for
   the consequence at v = r + 3 against the audit's paragraph on that gap (its line 90). Then the scope: the
   commission's "The full strict-gap question stays open." and
   "Keep base-anchor and terminal reachability audits for later."
   Add what the theorems do NOT say: which of the two alternatives at v = u + ρ + 3 occurs; nothing about sharing at
   a pair with v > u + ρ + 3; no identification of the sharing contact with a named cell; no base anchor; nothing
   for the terminal question; no statement that a pair satisfying the hypotheses exists.
7. `## 7. Verification` — five short subsections:
   `### 7.1 Builds` (your explicit builds and compiles of the two modules in Phases 1, 1b and 1c, the repository
   build of record of Phase 3: commands, times, exit statuses, job counts from your logs; that the repository's
   default build target does not include the new modules, which is why they are built explicitly — only what your
   logs show; warnings: none or which; the commission:
   "Build each new module explicitly and run the repository build serially on the M2."; and, plainly, that in the
   six runs of record and in the repository build of record Lake compiled nothing and replayed the build products
   of your Phase 1c, items F3 and F4: the compilations of the two modules after their last change are your Phase 1c
   build and compiles, the new driver's explicit `lake env lean` calls in its runs, and the session's serial build
   of the isolated snapshot, item D1);
   `### 7.2 The statements against the contracts` (items B1, C1 to C7: fixed before the brief; the contracts in the
   commission's notation closed in an independently written Lean file; the printed types equal; the captured
   signatures against the fixed targets and pinned byte for byte by the driver's W11; the docstring corrections of
   Phases 1b and 1c and who found what; and your own conformance results, by your logs);
   `### 7.3 The focused driver` (the commission: "Capture the elaborated signatures. Inventory every new proof-module constant by defining module and exact kernel identity, including private and generated names. Compare against an independent inventory from the compiled environment."
   what the five files are, one or two lines each, and that the four program files were made from the four of
   `scripts/plateau_south_support_side/` by replacements; the run of record: start, end, exit, last line; the
   inventory: the total and its parts by kind of name and by module, with a table of all declarations — index, kind,
   defining module, name, dependencies — made by script from the run of record's files, and where the kernel
   identities are; that every dependency is one of propext, Classical.choice and Quot.sound;
   "Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts." — the source scan and what it excludes; the controls: how
   many, and that each behaved as required or was a "report" item, from your results file; items E1 to E3, with the
   limits of E2 stated as what they are);
   `### 7.4 The exporter and nanoda check` (the commission:
   "From an isolated snapshot of the final sources, export the full dependency closure and check it with pinned nanoda under the propext, Classical.choice and Quot.sound policy. Include the valid, ill-typed, forbidden-axiom and public-target proof-body mutation controls. Record actual commands, statuses, source/export hashes and a manifest." items D1 to D7, in your own words but with
   the figures as given; say exactly what kind of independence it has and has not; which inventory was obtained
   independently of which);
   `### 7.5 The five inherited drivers` (the commission's paragraph, its line 37, QUOTED by script; the five runs,
   each once: start, end, exit, last line, line count; the fourteen and four times five outputs identical to their
   baseline blobs under `docs/m2_south_support_side_shared_base_curve_evidence/` at its root, `focused_f2_f3/`,
   `focused_top_right_cell/`, `focused_lower_row_separation/` and `focused/`, by your comparison and by the
   session's, items F1 to F3; the disposable checkout: what it is, who made it and how, what it holds and what it
   does not, item F6, and that its build directory was copied, not built afresh — say what that means for what run 1
   shows; what else run 1 wrote there, item F4; how the runs were started and their times, item F5; that the
   comparisons were made before any copy was staged, and that copies are placed in the evidence folder with their
   digests; the new theorems' own evidence is `focused/` (the new driver's run of record) and `nanoda/` (the
   session's export-and-check), named apart from the five inherited runs).
8. `## 8. Preservation` — the three baseline lists and that every check found them unchanged (item G, and your own
   `shasum -c` runs): the commission's totals, QUOTED ("Preserve all 10,510 inherited paths, including all 826 Lean sources, frozen M6, 1,321 paths under docs/m6_* and the 9,778 files in 114 existing archive directories."
   "Add no path inside an inherited archive."); the author's untracked
   files, count and digest only. What is new: the record, the two modules, the five driver files, the evidence
   folder, this report. The comparison of the COMMIT's tree with its parent by path, mode and blob can only be made
   after the commit: say that it is the session's check after the commit, reported to the author, and that this
   report cannot contain it; the last recheck of the private baseline before the commit is recorded in the evidence
   folder (`orchestrator_checks/`), not here.
9. `## 9. Limits, failures and unverified claims` — by party and exhaustively from the logs: (a) the commission's
   obligations: go through its sections 1 to 3 and its last paragraph and say for each obligation whether it is
   met, and by what; where one is met in another form than the commission's words, say so (a focused driver
   directory under `scripts/` counted among the "focused evidence"; the disposable checkout as a local clone with
   the new files copied in and a copied build directory; S(y) without a definition; private helpers of a frozen
   module proved again in the new module); the open question in the commission's words; (b) what the driver does not
   establish (your own list, and the limits of item E2); (c) the nanoda check's standing (the heading of item D);
   (d) your own breaches and failures of ALL phases with counts from your logs (item H gives the session's counts:
   compare, and report a difference instead of adjusting), and the session's own list by reference to
   `process/my_failures.txt` with its item count; (e) what nobody verified: the proofs of inherited theorems were
   not re-read (they are kernel-checked through the build and re-checked by nanoda as dependencies); the independent
   review that the commission cites was seen by neither party; executable behaviour; (f) no stage evaluation
   ("No stage evaluation anywhere, including scratch, #eval or #reduce."):
   say what was checked for that and by whom — only what a log shows.
10. `## 10. Evidence map` — the paths a reader needs, in a short list: the record, the two modules, the driver, the
   evidence folder's parts (section 3 below), and the commands that re-run the checks (the usage lines of the
   verifier and of the five focused drivers), each into a NEW destination.

Rules for the text (each sentence is checked against a log or a source line before it is written):
- A number, a time or a digest goes into the text only from an output you saw (yours) or from
  `P4/session_figures.txt` (the session's). Every time carries its date. Who did what is said by party ("the
  subagent", "the orchestrating session"); no blanket sentence about conduct ("no rule was broken", "everything was
  verified").
- "Kernel-checked by the pinned Lean" only of what `lake` or `lean` compiled without error in your own runs: the
  eight public theorems, their private helpers and the generated auxiliaries. "Checked by nanoda" only by the
  session's figures.
- Never a sentence saying or implying that a pair with v = u + ρ + 3 or v = u + ρ + 4 exists, that a pair reachable
  from blank was exhibited or excluded, that sharing holds or fails at an actual pair, which of the two alternatives
  occurs, or that anything follows for a base anchor or for the terminal question; never say that a result is
  "nearer" or that the strict-gap question is "almost" settled.
- Never call the nanoda check "independent" without saying of what; never present it as a third party's.
- Statements are quoted verbatim (by script) or described as "in words"; a paraphrase is never set as a statement.
  A quotation outside a code block is TAGGED: `«text»[C:<n>]` or `«text»[C:<n>-<m>]` for the commission, where the
  numbers are lines of the verbatim record
  `docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md` (52 lines; the commission is its
  lines 12 to 52, so line n of the commission is line n + 11 of the record), and `«text»[M2:<repository path>:<n>]`
  or `«text»[M2:<path>:<n>-<m>]` for a file of the repository (a document, a Lean file, a script). The text between
  the guillemets, white space collapsed, must occur in the named line or lines (joined by single spaces). I check
  every tag with a script of my own that shares no code with yours. Check them yourself with a quotation-check script
  over the whole text and keep its output as `A/final/quote_check_main_text_v1_out.txt`. Every citation of a
  declaration by `path:line` (a name followed by its file and line) is checked by a second script of yours (the
  cited line holds the cited name); keep its output as `A/final/cite_check_main_text_v1_out.txt`.
- No commit hash of this milestone, no "pushed", no "tagged", no future tense about what the author will do. No
  path outside the repository, no agent id, no e-mail address, no file counts of the evidence folder (the README
  and the manifest carry those).
- In prose use c★ (the theorems' `c`), q★ = ⟨c★, south⟩, y, b and r = u + ρ as the commission does; where a quoted
  Lean line binds a variable under another name, say so once.
- Reading: beyond the earlier briefs' permissions you may read, in this phase,
  `docs/m2_larger_gap_first_contact_shared_curve_audit.md` in full, sections 7 to 10 of
  `docs/m2_south_support_side_shared_base_curve_report.md` (the model for sections 7 to 10 here), `REC` and the
  fourteen outputs in `CK`. Nothing else under `docs/` beyond the earlier lists. The six Replay modules stay closed;
  no wildcard or directory in a content command under `TurmiteLean/`.

## 3. Task B — your staging tree (in scratch; nothing placed)
Prepare the files of YOUR work for the evidence folder, as a tree `A/stage_1/place/` holding them at their
repository-relative paths, and a map `A/stage_map_1.tsv` (one line per file: repository-relative path, TAB, the
absolute scratch source; byte copies, mode 644). `EV` =
`docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence`. Destinations:
- `EV/` itself — the FOURTEEN outputs of run 1 under their names, byte copies from
  `CK/docs/m2_first_contact_visit_count_parity_outputs/` (the commission: "Compare first, then copy the results into the new milestone evidence."
  — your comparison of Phase 3 came first); `EV/verify_parity_output.txt` (the byte copy of
  `A/record_parity_run.txt`); `EV/parity_run/` — `start.txt` and `end.txt` (your exit file) of run 1;
- `EV/focused_f2_f3/` — the five files of `REC/focused_f2_f3/`, under their names; `EV/focused_f2_f3_run/` —
  `start.txt`, `end.txt` and `focused_run_output.txt` (the byte copy of `A/record_f2f3_run.txt`);
- `EV/focused_top_right_cell/` and `EV/focused_top_right_cell_run/` — likewise from `REC/focused_top_right_cell/`
  and `A/record_trc_*`;
- `EV/focused_lower_row_separation/` and `EV/focused_lower_row_separation_run/` — likewise from
  `REC/focused_lower_row_separation/` and `A/record_lrs_*`;
- `EV/focused_south_support_side/` and `EV/focused_south_support_side_run/` — likewise from
  `REC/focused_south_support_side/` and `A/record_sss_*`;
- `EV/focused/` — the five files of `REC/focused_first_contact_visit_count/`, under their names (the new theorems'
  checks, recorded separately); `EV/focused_run/` — `start.txt`, `end.txt` and `focused_run_output.txt` (the byte
  copy of `A/record_fcv_run.txt`);
- `EV/repository_build_run/` — `start.txt`, `end.txt` and `build_output.txt` (the byte copy of
  `A/record_build_run.txt`);
- `EV/subagent/phase1/inventory_out.txt` — the output of your Phase 1 inventory (`A/inventory_out.txt`), and
  `EV/subagent/phase1c/inventory_out_1c.txt` — the output of your Phase 1c inventory (`A/inventory_out_1c.txt`),
  under exactly these two paths: the session's nanoda README cites them;
- everything else under `EV/subagent/`, in subfolders of your choice (`logs/`, `phase1/`, `phase1b/`, `phase1c/`,
  `driver_development/`, `controls/`, `runs_of_record/`, `phase4/` or similar): your logs (clock, steps, conduct,
  failures); the preflight, status and baseline-check outputs of every phase; the build and compile logs; your
  conformance files and their outputs; your inventory file and its outputs; your scans and helper scripts; the saved
  module copies of Phases 1, 1b and 1c with the three pairs of diffs; `make_driver.py`, the replacement table and the
  diffs against the model; the development runs' outputs and ONE digest listing of each development destination in
  place of its files (the run of record holds the same bytes); the controls: the generator script, the commands and
  results files and ONE digest listing of the control inputs in place of the tampered copies themselves; the Phase 3
  tables, listings, comparison outputs and scripts.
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
   message; STOP if one differs); HEAD, branch, the status per rule 4 (20 lines); nothing staged; the seven frozen
   digests; a listing of `CK/docs/m2_first_contact_visit_count_parity_outputs` (the fourteen files) and of the five
   destinations under `REC` (five files each).
1. Read `P4/session_figures.txt` and `P4/my_failures.txt` in full. Every figure of mine that you cannot reconcile
   with your own logs is a finding: report it, do not adjust.
2. Task A. Count the prose words and the longest line outside code blocks, tables and block quotations. Run your
   quotation check and your citation check.
3. Check your text against your logs once more, sentence by sentence, and list in `A/final/claims_v1.txt` every
   number, time and digest of the text with the file it comes from.
4. Task B, the logs last.
5. State check, read-only: status (20 lines, unchanged), nothing staged, `diff --stat` empty, the seven digests.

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
