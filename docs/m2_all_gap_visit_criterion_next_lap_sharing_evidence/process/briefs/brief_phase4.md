# Brief — M2: all-gap visit criterion and public next-lap sharing — Phase 4 (the report's first version; your staging tree; nothing placed)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules 1
to 16) and the briefs of Phases 2 and 3 stay in force with the changes stated here. This brief is
`P4/brief_agv_phase4.md`, `P4` = `/private/tmp/claude-501/s/287161708042/scratchpad/agv_inputs_phase4` (read-only; it
also holds `session_figures.txt` and `my_failures.txt`). The commission wins over every brief. Nothing here authorises
a push, a tag, an amend, a change of any file in the repository, staging, a commit, a run of Lean, Lake, a verifier or
a driver, or any network use. **In this phase you write NOTHING into the repository and you start NO Lean, Lake,
verifier or driver process**: every file you make lies under `A`
(`/private/tmp/claude-501/s/287161708042/scratchpad/agv`). ONE tool call per message, as before.

**Findings and decisions are TEXT.** Whatever you find wrong in a text or a figure of mine comes back in your
hand-back and in no file. If the harness refuses a tool call: stop, do not retry, do not rename, and hand back what
you have, with the refused content between `=====BEGIN <path>=====` and `=====END <path>=====` lines.

## 1. What stands after Phase 3
Every clock time in this brief is GMT on 2026-12-09 unless it carries the date 2026-12-10.
- Phase 3 is ACCEPTED. By your start and exit files, which I read, the seven runs of record and the repository build
  each exited 0. By my own comparison the fourteen and the five times five outputs are identical to their 0a9680af
  blobs and to the working-tree files, and the new driver's five outputs are identical to your development run's
  (items F1 to F3 of `P4/session_figures.txt`). I have no finding on Phase 3.
- What Phase 3 showed, and what the report must say plainly (items F3, F4 and F6): in the seven runs and in the
  repository build Lake compiled NOTHING. Every Lake job in them was a replay of build products that existed before:
  in the repository those of your Phase 1 (the two modules' compiled files are of 23:06:12 and 23:11:00), in `CK`
  my copy of the repository's build directory. The fresh compilations inside the runs are the scripts' own
  `lake env lean` calls. The accepted verifier's `toolchain.txt` has another format than the focused drivers' (159
  against 106 bytes); the verifier's and the five inherited drivers' are identical to their baseline blobs.
- My script audit of your Phase 3 record: TWO messages with two Read calls each (your hand-back reports both), no
  command with a second `cd`, no compaction mark, one error-flagged result (an Edit, 23:53:45). By my audit's test
  13 commands name a repository path in relative form: the launch of run 1, the six launches of the focused drivers
  and six comparison commands (23:54:20, 23:55:19, 23:55:38, 23:55:56, 23:56:15 and 23:56:34); none writes to such
  a path by that test. Between the submission of run 1 and 23:54:05 the record holds 50 Read calls of your captured
  output file; your hand-back gives an estimate (item F5). Give your own counts from your logs in the report, and
  report a difference instead of adjusting.
- My state check after Phase 3 (23:59:16): HEAD is the baseline on the milestone branch; 20 status entries, the
  author's 17 and three of this milestone; nothing staged; the three baseline lists unchanged.
- After your hand-back I compared the compiled files of the two modules in the repository with those of my fresh
  build of the snapshot, constant by constant (item D7): 5 of 5 and 9 of 9 identical.
- The seven frozen files stay FROZEN at the digests given in the Phase 3 brief (rehashed by me at 00:11:36 on
  2026-12-10: unchanged).
- `CK` (`/private/tmp/claude-501/s/287161708042/scratchpad/agv_checkout`) holds, in
  `docs/m2_all_gap_sharing_parity_outputs`, the fourteen outputs of run 1; `REC`
  (`/private/tmp/claude-501/s/287161708042/scratchpad/agv_record`) holds the six destinations of runs 2 to 7, five
  files each. Both are read-only for you from now on. The repository holds NO evidence folder yet.
- A trap for Task B: the scratch root itself begins with `/private/`, so a pattern such as `*/private/*` matches
  EVERY path under it (a `find` of mine found nothing through exactly this: item 15 of `P4/my_failures.txt`).
  Leave your `A/private/` folder out by its full path prefix.
- Decisions of mine that the report states as the session's: item B2 of `P4/session_figures.txt`.

## 2. Task A — the report, first version (in scratch)
The commission's hand-back sentence: "Hand back the commit and parent, public import path and exact types, both wording corrections, kernel and control results, inherited comparisons, preservation totals and any outstanding obligation." Its section 2:
"In the new report identify the two passages in docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md at 0a9680af and explicitly supersede their wording." And its section 3:
"Add the fresh proof module or modules, the verbatim commission, one report and focused evidence."

Write `A/final/main_text_v1.md` (create `A/final/`). It will be placed in a later phase as
`docs/m2_all_gap_visit_criterion_next_lap_sharing_report.md`. Plain Markdown; lines of at most 118 characters outside
code blocks, tables and block quotations. Length: all ten sections together aim for 3,600 to 4,800 prose words, hard
limit 5,400 (count with a script; code blocks, tables and block quotations are not counted). Sections, in this order,
with these headings:

1. `## 1. Status` — six to eight sentences: what is now kernel-checked by the pinned Lean (TWO public theorems, their
   names and modules: `topRight_cell_shares_iff_visit` in `VisitCriterion`, `topRight_cell_shares_of_onGamma_succ` in
   `NextLapSharing`); that the second applies the first (say only what the sources show); that both are CONDITIONAL
   on their hypotheses and say nothing about whether a pair with those hypotheses exists, nor whether either side of
   the equivalence, or the premise of the implication, holds at any pair; that with the existing public
   `topRight_cell_ne_first_contact` both theorems are applied to that theorem's own cell in a Lean example of the
   session's conformance file (item C1 of the figures) and in yours; whether an obligation of the commission remains
   ("any outstanding obligation" — say plainly that both statements the commission
   asks for are proved as fixed, or, if you see a difference between a proved statement and the commission's words,
   state it here instead); that section 6 supersedes the wording of two passages of the earlier report, as the
   commission's section 2 asks; what stays open, in the commission's words
   ("Proving Visit(c) for every strict-gap pair remains an open problem outside this commission.");
   that the work is one local commit on the branch (no hash: the report cannot hold the hash of the commit that adds
   it).
2. `## 2. Starting point` — the baseline commit and its sole parent, the toolchain, the branch (items A2 to A4 of
   `P4/session_figures.txt`); the commission's sentence on the independent review, QUOTED
   ("The independent review accepts the eight public theorems and kernel evidence at 0a9680affec2892970485187bed6015164346875, sole parent 91357a8bafa38c51d3ad9a3112c0713e6395fc02."), with the plain statement that
   neither you nor the session has seen that review: it is known to both only through this sentence; the paper
   source of the criterion, `docs/m2_larger_gap_first_contact_shared_curve_audit.md` (its section 4; item (ii) of its
   section 0 and its line 49 for the next-lap statement) — a PAPER deduction, by that document's own standing; the
   verbatim record; the source snapshot: the seven new files with lines, bytes and sha256 (the two modules and the
   five driver files), as a table whose rows have the shape `` | `path` | lines | bytes | `sha256` | ``; no existing
   file changed.
3. `## 3. The two theorems and their contracts` — the two public names and their modules, and the one import path
   that gives both (`TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing`: say why one import suffices, from the
   module's import line); for each, the hypotheses exactly and in order and the conclusion in one line; then the
   elaborated statements VERBATIM in ONE code block, copied by script from
   `REC/focused_all_gap_sharing/plateau_all_gap_sharing_theorem_statements.txt` (say that this is Lean's own print,
   with fully qualified names and proof terms printed). Then, in prose: the commission's notation, QUOTED from the
   commission by script ("Use odd return indices u and v of the actual blank walk, u < v, BlankReturnDataEq u v and FirstSinglePass u v ρ."
   "Put r = u + ρ, σₘ = lapIter m Parity.blank, Tₘ = tiling σₘ, δ = labelDifference u v and t(i) = returnTime Parity.blank blank_blockAligned.finiteRotorSupport i."
   "Fix q★ = ⟨c, Side.south⟩."), its two abbreviations as a code block copied by
   script from the verbatim record (the commission's lines 13 to 17), and how the statements write them out: Shares
   and Visit appear written out in each statement, WITHOUT a definition (a decision of the session, item B2: the
   modules declare theorems only). Then the commission's sentences on the contracts, one by one, each QUOTED and
   answered from the statements:
   "Prescribe c in F = walkFootprint Parity.blank (t u) (t v) with the same conjunction as ShortestGap.lean lines 224–232:" (how the conjunction was compared: item C6);
   "The visit is to the cell z."
   "The side s witnesses incidence in the base tiling Tᵤ."
   "The right-hand side has no row, mask, label, exchange or OnGamma condition on ⟨z,s⟩."
   "Publish OnGamma σᵣ₊₁ q★ → Shares(c) under exactly the same base hypotheses."
   "Give its mathematical statement an ordinary importable public name in a fresh sibling module."
   (item C7: the public statement against the private lemma's);
   "The accepted module and its recorded inventory are to stay intact."
   (the new modules lie in a NEW directory, item B2; what the run of record of the inherited sixth driver shows for
   the accepted module's inventory, item F2);
   "Both contracts must elaborate with free u, v and ρ under the listed hypotheses."
   "Omit gap equalities and inequalities, a lower bound on ρ, slide or terminal hypotheses, and any assumption selecting a sharing contact."
   "Write independent Lean contract examples that import both public names and exercise both directions of A and the implication B."
   "Include the prescribed cell from topRight_cell_ne_first_contact and check that the same c and its literal south side appear throughout." (item C1 of the figures:
   the session's examples and which one binds the cell of `topRight_cell_ne_first_contact`; and your own conformance
   file, by your logs — say what each of the two files is and who wrote it when).
4. `## 4. Proof of the visit criterion` — the route against the commission's line 21, sentence by sentence, each
   QUOTED sentence followed by the line(s) of `VisitCriterion.lean` where it happens and the inherited declaration
   used (name, path, line, displayed by you now):
   "In the forward direction take z = y and s = b."
   "In the reverse direction keep the supplied z and s as the sharing witnesses."
   "Apply topRight_cell_south_support_side and labelDifference_admissible to get δ⟨z,s⟩ = 1 along the base connection."
   "A positive visit to z supplies a side on Γᵣ by gammaCell_iff."
   "Its label difference is zero by labelDifference_zero_on_gamma at offset ρ."
   "Use the two values and base arc constancy to put z in returnMask u v."
   "Apply mask_positive_iff_singlePass, then exclude z.2 ≤ −1 with topRight_cell_not_connected_lower_support on the same connection."
   "A private pointwise lemma is a convenient way to retain those witnesses."
   For each private helper involved give its statement verbatim in a code block by script and the argument in two
   to four sentences. Say which hypotheses each direction uses (only what the sources show), where the proof departs
   from the commission's route, if it does (if not, say that), and where classical reasoning enters in this module
   (each `Classical.byContradiction`, by line, and what it is used for).
5. `## 5. Proof of next-lap sharing` — the route against the commission's line 23, in the same manner, with
   `NextLapSharing.lean`'s lines:
   "The proof already exists as the private shares_of_onGamma_succ in TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean lines 222–256."
   "One short route uses onGamma_lap_confined, rules out Γᵣ by δ(q★) = 1, obtains the companion attachment in Tᵣ, and transfers its connection to Tᵤ using tile agreement on the whole base component."
   "The attachment cell then witnesses Visit(c), so A gives Shares(c)."
   "The private helpers at lines 129–219 are proof guides."
   "Reuse public results where available."
   Say which six private helpers are proved again with statement and proof unchanged and where each stands in
   `ShortestGap.lean` (item C7 gives the session's byte comparison; give your own comparison from your logs), that
   two of them stand in BOTH new modules, and how the new proof of the public theorem differs from the private
   lemma's proof at `ShortestGap.lean` lines 236 to 256 (only what the two sources show, by line). State that q★ is
   the literal `⟨c, Side.south⟩` throughout.
6. `## 6. Two passages of the earlier report superseded, and the scope of the result` — the commission's section 2:
   "In the new report identify the two passages in docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md at 0a9680af and explicitly supersede their wording."
   "Keep the baseline report, its manifest and the historical control files byte-for-byte."
   Three subsections.
   `### 6.1 Section 6 of the earlier report, lines 752 to 755`. Give the earlier passage as a block quotation (every
   line beginning with `> `) copied BY SCRIPT from lines 752 to 755 of
   `docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md` (the file equals its blob at 0a9680af: check
   that with `git hash-object` against `git rev-parse 0a9680af:<path>` and say so), name file and lines in the
   sentence before it, then state in one plain sentence that this wording is SUPERSEDED by the following text, and
   give the commission's replacement text as a block quotation copied BY SCRIPT from the commission's line 32 (line
   43 of the verbatim record) WITHOUT its opening and closing quotation marks, and nothing else: no word added,
   removed or reordered. Then, outside the quotation and in your own words, two or three sentences on how this
   milestone relates to it: the statement of the private lemma that the replacement text names is now the public
   `topRight_cell_shares_of_onGamma_succ` (item C7), proved through the visit criterion; nothing else changes in
   what is open.
   `### 6.2 Section 7.3 of the earlier report, lines 915 to 916`. The same construction: the earlier passage (lines
   915 to 916) as a block quotation by script; the sentence that it is superseded; the replacement text as a block
   quotation by script from the commission's line 35 (line 46 of the verbatim record) without its quotation marks.
   Then the evidence the commission names: "Cite subagent/controls/controls_prep.py lines 278–283 and 334–342 in the baseline evidence and scripts/plateau_first_contact_visit_count/check_outputs.py at W4 and W10."
   — cite `docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence/subagent/controls/controls_prep.py` lines
   278 to 283 (what they do: display them now) and lines 334 to 342 (likewise), and
   `scripts/plateau_first_contact_visit_count/check_outputs.py` at W4 and at W10 — for each rule the docstring line
   that states it and the code lines that apply it, displayed by you now (both files are unchanged from 0a9680af:
   say how you know). Then "Identify the regenerated-inventory observation as a reading of the checker."
   — say plainly which sentence of the replacement text that is, that it is a READING of the checker's code (the
   loop over the required targets under W4, which runs before the signature check W10) and NOT the result of a
   control: no inventory was regenerated by Lean from a changed module at the baseline, and none in this milestone.
   Then, as a separate and clearly labelled observation about THIS milestone's new checker only: what the third part
   of your control C17 did (a CONSTRUCTED copy whose records were rewritten consistently, not a regenerated
   inventory), with its exit status and first diagnostic line from your results file, and that the new checker's W4
   code is the model's (by your replacement table). Then
   "Treat this as a reporting correction."
   "The inherited verifier requires no change for this milestone."
   — say that no file of the baseline was changed for it: the earlier report, its manifest and its control files
   are among the baseline paths that every preservation check found unchanged (section 8).
   `### 6.3 Scope`. The commission:
   "Proving Visit(c) for every strict-gap pair remains an open problem outside this commission."
   "Defer base-anchor and terminal reachability audits."
   Add what the two theorems do NOT say: whether Visit(c) holds at any pair; whether q★ lies on the origin curve of
   the lap r + 1 at any pair; no identification of the sharing contact with a named cell (it is existential); no base
   anchor; nothing for the terminal question; no statement that a pair satisfying the hypotheses exists.
7. `## 7. Verification` — five short subsections:
   `### 7.1 Builds` (the commission: "Build each new module explicitly and run the repository build serially on the M2." — your explicit
   builds and compiles of the two modules in Phase 1, the repository build of record of Phase 3: commands, times,
   exit statuses, job counts from your logs; that the repository's default build target does not include the new
   modules, which is why they are built explicitly — only what your logs show; warnings: none or which; and what
   items F3 and F4 of the figures say about which Lake jobs in the runs of record compiled and which replayed);
   `### 7.2 The statements against the contracts` (items B1, C1 to C7: fixed before the brief; the contracts in the
   commission's notation closed in an independently written Lean file; the printed types equal; the captured
   signatures against the fixed targets and pinned byte for byte by the driver's W11; and your own conformance
   results, by your logs; "Capture elaborated signatures.");
   `### 7.3 The focused driver` (the commission: "Inventory all new proof-module constants, including private and generated declarations, by exact kernel identity, kind and defining module."
   "Reconcile the focused evidence and export roots with an independent inventory from the compiled environment."
   — what the five files are, one or two lines each, and that the four program files were made from the four of
   `scripts/plateau_first_contact_visit_count/` by replacements; the run of record: start, end, exit, last line; the
   inventory: the total and its parts by kind of name and by module, with a table of all declarations — index, kind,
   defining module, name, dependencies — made by script from the run of record's files, and where the kernel
   identities are; that every dependency is one of propext, Classical.choice and Quot.sound;
   "Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts." — the source scan and what it excludes; the controls: how
   many, and that each behaved as required or was a "report" item, from your results file; items E1 to E3, with the
   limits of E2 stated as what they are);
   `### 7.4 The exporter and nanoda check` (the commission:
   "From an isolated snapshot of the final sources, export the full dependency closure and check it with pinned nanoda, permitting only propext, Classical.choice and Quot.sound."
   "Match the export to the compiled declarations."
   "Include the valid, ill-typed and forbidden-axiom controls and one rejected proof-body mutation per new public target."
   "Record commands, statuses, source and export hashes, and a manifest."
   — items D1 to D8, in your own words but with the figures as given; say exactly what kind of independence it has
   and has not; which inventory was obtained independently of which);
   `### 7.5 The six inherited drivers` (the commission's paragraph, its line 45, QUOTED by script, and its mapping as
   a code block copied by script from the verbatim record (the commission's lines 47 to 52); the six runs, each
   once: start, end, exit, last line, line count; the fourteen and five times five outputs — 39 files — identical to
   their blobs at 0a9680af under `docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence/` at its root,
   `focused_f2_f3/`, `focused_top_right_cell/`, `focused_lower_row_separation/`, `focused_south_support_side/` and
   `focused/`, by your comparison and by the session's, items F1 and F2; the disposable checkout: what it is, who
   made it and how, what it holds and what it does not, item F6, and that its build directory was copied, not built
   afresh — say what that means for what run 1 shows; what else run 1 wrote there, item F4; how the runs were
   started and their times, item F5; that the comparisons were made before any copy was staged, and that copies are
   placed in the evidence folder with their digests; the new theorems' own evidence is `focused/` (the new driver's
   run of record) and `nanoda/` (the session's export-and-check), named apart from the six inherited runs).
8. `## 8. Preservation` — the three baseline lists and that every check found them unchanged (item G, and your own
   `shasum -c` runs): the commission's totals, QUOTED ("Make one additions-only local commit."
   "Preserve all 11,095 inherited paths, including 830 Lean sources, frozen M6, all 1,321 docs/m6_* paths and 10,354 files in 115 prior archives."
   "Add nothing inside those archives."); the author's untracked files,
   count and digest only ("Recheck the private baseline by the established content-list method and report only its count and SHA-256, expected 1,514 and e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c.").
   What is new: the record, the two modules, the five driver files, the evidence folder, this report. The comparison
   of the COMMIT's tree with its parent by path, mode and blob can only be made after the commit: say that it is the
   session's check after the commit, reported to the author, and that this report cannot contain it; the last
   recheck of the private baseline before the placement is recorded in the evidence folder
   (`orchestrator_checks/`), not here.
9. `## 9. Limits, failures and unverified claims` — by party and exhaustively from the logs: (a) the commission's
   obligations: go through its sections 1 to 3 and its last paragraph and say for each obligation whether it is
   met, and by what; where one is met in another form than the commission's words, say so (a focused driver
   directory under `scripts/` counted among the "focused evidence"; the disposable checkout as a local clone with
   the new files copied in and a copied build directory; Shares and Visit without definitions; private helpers of
   the accepted module proved again in the new modules; the nanoda chain run once, item D1); the open question in
   the commission's words; (b) what the driver does not establish (your own list, and the limits of item E2); (c)
   the nanoda check's standing (the heading of item D); (d) your own breaches and failures of ALL phases with counts
   from your logs (item H gives the session's counts: compare, and report a difference instead of adjusting), and
   the session's own list by reference to `process/my_failures.txt` with its item count; (e) what nobody verified:
   the proofs of inherited theorems were not re-read (they are kernel-checked through the build and re-checked by
   nanoda as dependencies); the independent review that the commission cites was seen by neither party; the paper
   audit's deductions beyond the two statements; executable behaviour; (f) no stage evaluation
   ("No stage evaluation anywhere, including scratch, #eval or #reduce."):
   say what was checked for that and by whom — only what a log shows.
10. `## 10. Evidence map` — the paths a reader needs, in a short list: the record, the two modules, the driver, the
   evidence folder's parts (section 3 below), and the commands that re-run the checks (the usage lines of the
   verifier and of the six focused drivers), each into a NEW destination.

Rules for the text (each sentence is checked against a log or a source line before it is written):
- A number, a time or a digest goes into the text only from an output you saw (yours) or from
  `P4/session_figures.txt` (the session's). Every time carries its date. Who did what is said by party ("the
  subagent", "the orchestrating session"); no blanket sentence about conduct ("no rule was broken", "everything was
  verified").
- "Kernel-checked by the pinned Lean" only of what `lake` or `lean` compiled without error in your own runs: the two
  public theorems, their private helpers and the generated auxiliaries. "Checked by nanoda" only by the session's
  figures.
- Never a sentence saying or implying that an admissible pair exists, that a pair reachable from blank was exhibited
  or excluded, that sharing or a visit holds or fails at an actual pair, that q★ lies or does not lie on an origin
  curve at an actual pair, or that anything follows for a base anchor or for the terminal question; never say that a
  result is "nearer" or that the strict-gap question is "almost" settled.
- Never call the nanoda check "independent" without saying of what; never present it as a third party's.
- Statements are quoted verbatim (by script) or described as "in words"; a paraphrase is never set as a statement.
  A quotation outside a code block and outside a block quotation is TAGGED: `«text»[C:<n>]` or `«text»[C:<n>-<m>]`
  for the commission, where the numbers are lines of the verbatim record
  `docs/m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md` (67 lines; the commission is its lines
  12 to 67, so line n of the commission is line n + 11 of the record), and `«text»[M2:<repository path>:<n>]` or
  `«text»[M2:<path>:<n>-<m>]` for a file of the repository (a document, a Lean file, a script). The text between the
  guillemets, white space collapsed, must occur in the named line or lines (joined by single spaces). I check every
  tag with a script of my own that shares no code with yours. Check them yourself with a quotation-check script over
  the whole text and keep its output as `A/final/quote_check_main_text_v1_out.txt`. The FOUR block quotations of
  section 6 are checked by a script of yours that compares each, with the `> ` prefixes removed and white space
  collapsed, with its source lines (for the two replacement texts: the commission's line without its first and last
  character, which are the quotation marks); keep its output as `A/final/block_check_main_text_v1_out.txt`. Every
  citation of a declaration by `path:line` (a name followed by its file and line) is checked by a further script of
  yours (the cited line holds the cited name); keep its output as `A/final/cite_check_main_text_v1_out.txt`.
- No commit hash of this milestone, no "pushed", no "tagged", no future tense about what the author will do. No
  path outside the repository, no agent id, no e-mail address, no file counts of the evidence folder (the README
  and the manifest carry those).
- In prose use c (the prescribed cell), q★ = ⟨c, south⟩, y, b, z, s and r = u + ρ as the commission does; where a
  quoted Lean line binds a variable under another name, say so once.
- Reading: beyond the earlier briefs' permissions you may read, in this phase,
  `docs/m2_larger_gap_first_contact_shared_curve_audit.md` in full; lines 732 to 756 and 819 to 921 of
  `docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md` (the two sections that hold the two passages)
  and its sections 7 to 10 as the model for sections 7 to 10 here;
  `docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence/subagent/controls/controls_prep.py` lines 270 to
  345; `REC` and the fourteen outputs in `CK`. Nothing else under `docs/` beyond the earlier lists. The six Replay
  modules stay closed; no wildcard or directory in a content command under `TurmiteLean/`.

## 3. Task B — your staging tree (in scratch; nothing placed)
Prepare the files of YOUR work for the evidence folder, as a tree `A/stage_1/place/` holding them at their
repository-relative paths, and a map `A/stage_map_1.tsv` (one line per file: repository-relative path, TAB, the
absolute scratch source; byte copies, mode 644). `EV` = `docs/m2_all_gap_visit_criterion_next_lap_sharing_evidence`.
Destinations:
- `EV/` itself — the FOURTEEN outputs of run 1 under their names, byte copies from
  `CK/docs/m2_all_gap_sharing_parity_outputs/` (the commission has the comparison come
  "before copying results into the new evidence" — your comparison
  of Phase 3 came first); `EV/verify_parity_output.txt` (the byte copy of `A/record_parity_run.txt`);
  `EV/parity_run/` — `start.txt` and `end.txt` (your exit file) of run 1;
- `EV/focused_f2_f3/` — the five files of `REC/focused_f2_f3/`, under their names; `EV/focused_f2_f3_run/` —
  `start.txt`, `end.txt` and `focused_run_output.txt` (the byte copy of `A/record_f2f3_run.txt`);
- `EV/focused_top_right_cell/` and `EV/focused_top_right_cell_run/` — likewise from `REC/focused_top_right_cell/`
  and `A/record_trc_*`;
- `EV/focused_lower_row_separation/` and `EV/focused_lower_row_separation_run/` — likewise from
  `REC/focused_lower_row_separation/` and `A/record_lrs_*`;
- `EV/focused_south_support_side/` and `EV/focused_south_support_side_run/` — likewise from
  `REC/focused_south_support_side/` and `A/record_sss_*`;
- `EV/focused_first_contact_visit_count/` and `EV/focused_first_contact_visit_count_run/` — likewise from
  `REC/focused_first_contact_visit_count/` and `A/record_fcv_*`;
- `EV/focused/` — the five files of `REC/focused_all_gap_sharing/`, under their names (the new theorems' checks,
  recorded separately); `EV/focused_run/` — `start.txt`, `end.txt` and `focused_run_output.txt` (the byte copy of
  `A/record_agv_run.txt`);
- `EV/repository_build_run/` — `start.txt`, `end.txt` and `build_output.txt` (the byte copy of
  `A/record_build_run.txt`);
- `EV/subagent/phase1/inventory_out_2.txt` — the output of your Phase 1 inventory (`A/inventory_out_2.txt`), under
  exactly this path: the session's nanoda README cites it;
- everything else under `EV/subagent/`, in subfolders of your choice (`logs/`, `phase1/`, `driver_development/`,
  `controls/`, `runs_of_record/`, `phase4/` or similar): your logs (clock, steps, conduct, failures); the preflight,
  status and baseline-check outputs of every phase; the build and compile logs; your conformance files and their
  outputs (the failed first runs too); your inventory files and their outputs; your scans and helper scripts;
  `make_driver.py`, the replacement table and the diffs against the model; the development runs' outputs and ONE
  digest listing of each development destination in place of its files (the run of record holds the same bytes);
  the controls: the generator script, the commands and results files and ONE digest listing of the control inputs in
  place of the tampered copies themselves; the Phase 3 tables, listings, comparison outputs and scripts.
- The full listings of your `shasum -c` runs over the tracked list are NOT placed. Place instead, beside where each
  would lie, one summary file for each (the listing's name with `_summary` before `.txt`), written by one script:
  the command as run, its start and end from your clock, the number of lines, the number of lines ending in
  `: OK`, the number of other lines, and the sha256 and size of the full listing.
- Never staged: anything under `A/private/`; any file that holds a name of an untracked file of the author (if a
  status output of yours holds one, leave the file out and say so).
- Naming: only `[A-Za-z0-9_.-]` in names; no destination ends in `.lean`, `.olean`, `.ilean` or `.ndjson` (append
  `.txt`); no name contains the two words that the first brief's rule on scratch names excludes; no link; no empty
  file unless it is evidence that an output was empty (say which). The report's text versions and its checks are
  added in a later phase, not now. Your log files are copied LAST, each closed by one line that says that the placed
  copy ends there, with the clock reading.
Then `A/stage_1/MANIFEST.txt`: sha256, size, repository-relative path, source, one line per file, the fields
separated by two spaces; and a listing of what you left out and why (`A/stage_1/left_out.txt`).

## Steps
0. Preflight, read-only: `date -u`; the digests of this brief and of the two other files of `P4` (given in my
   message; STOP if one differs); HEAD, branch, the status per rule 4 (20 lines); nothing staged; the seven frozen
   digests; a listing of `CK/docs/m2_all_gap_sharing_parity_outputs` (the fourteen files) and of the six
   destinations under `REC` (five files each).
1. Read `P4/session_figures.txt` and `P4/my_failures.txt` in full. Every figure of mine that you cannot reconcile
   with your own logs is a finding: report it, do not adjust.
2. Task A. Count the prose words and the longest line outside code blocks, tables and block quotations. Run your
   quotation check, your block-quotation check and your citation check.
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
