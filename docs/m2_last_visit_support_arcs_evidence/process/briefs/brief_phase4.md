# Brief — M2: last visit to the top-right cell and exclusion of two support arcs — Phase 4 (the report's first version; your staging tree; nothing placed)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules
1 to 16) and the briefs of Phases 2 and 3 stay in force with the changes stated here. This brief is
`P4/brief_lvs_phase4.md`, `P4` = `/private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_phase4` (read-only; it also holds `session_figures.txt` and `my_failures.txt`).
The commission wins over every brief. Nothing here authorises a push, a tag, an amend, a change of any file in the
worktree, staging, a commit, a run of Lean, Lake, a verifier or a driver, or any network use. **In this phase you
write NOTHING into the worktree and you start NO Lean, Lake, verifier or driver process**: every file you make lies
under `A` (`/private/tmp/claude-501/s/287161708042/scratchpad/lvs`). ONE tool call per message, as before. `ORIG` stays untouchable for you.

**Findings and decisions are TEXT.** Whatever you find wrong in a text or a figure of mine comes back in your
hand-back and in no file. If the harness refuses a tool call: stop, do not retry, do not rename, and hand back what
you have, with the refused content between `=====BEGIN <path>=====` and `=====END <path>=====` lines.

## 1. What stands after Phase 3
Hand-back 3 is received (`PHASE 3 COMPLETE`). All times 2026-12-13 GMT.

- My script audits of a copy of your record, for the calls after my Phase 3 message: 375 tool calls (33 commands,
  334 Read calls, 5 Edit, 2 Write, the hand-back); 2 messages with more than one tool call (two Read calls
  each, 01:32:27 and 01:33:04), as you report; 0 commands without the leading `cd`, 0 with a second `cd`; no git
  mutation, no network command; 9 commands naming a repository path in relative form, 0 of them writing to
  one (the count equals the nine prescribed commands: run 1's destination and the script path of runs 2 to 9; the
  two log texts you report in addition are not flagged by my script — keep your own count); 0 calls naming
  the original checkout, 0 naming vant-hunts, 1 naming Turmites (an Edit of your own `conduct.txt`, the word in its
  text). Error-flagged results: 158 — the refused Edit you report and 157 Read calls of an exit file that did not
  exist yet. You write that you did not count the latter; the count is mine and goes into the report as mine (item
  H). My brief forbade Bash commands between a launch and its notice, not Read calls: it is not a breach.
- Compaction: my copy holds 1 compaction mark, stamped 01:37:21, inside run 1, as you report. For Phase 2
  you reported a harness note and my copy holds no mark there: item H gives both statements; the report states
  each under its party and reconciles nothing.
- State at 02:08:19: HEAD `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471` on `lean/m2-last-visit-two-support-arcs-2026-12-12`; 3 status
  lines (8 with every untracked file listed); 0 staged; 0 tracked files modified; the eight frozen files (the
  record and the seven sources) have their frozen digests.
- My own comparison of the outputs (01:57:03; item F1): the fourteen and the seven times five are identical to their
  blobs at a3d09ee7 and to the working-tree files; the new driver's five equal those of development run 2. Every
  one of the 54 digests in my comparison occurs in your hand-back: your figures and mine agree.
- The captured output of run 1 against the previous one (01:58:38; item F2): my classification agrees with yours —
  only Lake's progress lines differ (93 `Built`, 8 `Replayed` and 18 moved lines only in this run; 16 `Replayed` and
  the same 18 only in the previous one).
- Preservation: my re-hash of all 12,380 tracked files found every one unchanged (item G); my read-only check of
  the original checkout at 01:59:52 found its index, its tracked files and the private baseline unchanged (item G2).
- My failures list has 25 items now (`P4/my_failures.txt`).

## 2. Task A — the report, first version (in scratch)
The commission asks for "one report" in the commit and says of it: "Distinguish examples from public declarations in the report."
"Supersede the following three wordings in the new report, leaving the audit and its instruction record byte-for-byte intact."
"Cite the relevant sources." "Explain exactly what the results leave open."
"Make no existence claim about admissible pairs."

Write `A/final/main_text_v1.md` (create `A/final/`). It will be placed in a later phase as
`docs/m2_last_visit_support_arcs_report.md`. Plain Markdown; lines of at most 118 characters outside code blocks,
tables and block quotations. Length: all ten sections together aim for 5,000 to 6,500 prose words, hard limit
7,500 (count with a script; code blocks, tables and block quotations are not counted; the tagged quotations that
this brief asks for count as prose). Sections, in this order,
with these headings:

1. `## 1. Status` — six to nine sentences: what is now kernel-checked by the pinned Lean: FOUR public theorems,
   their names and modules (`topRight_cell_north_history_eq_natParity_last_pass`, the commission's A,
   `topRight_cell_last_pass_exchanged`, its B, and `topRight_cell_side_history_eq_natParity_last_pass`, its C, in
   `LastVisit`; `not_both_entry_sides_support_of_gap_three`, its D, in `SupportArcs`); how A, B and C depend on
   one another in the source (only what the source shows); that all four are CONDITIONAL on their hypotheses and
   say nothing about whether a pair with those hypotheses exists, nor which parity the last visiting lap has at
   any pair, nor whether a cell with one supporting entry side exists at any pair; that the two further
   propositions of the commission's section 3 (the criterion `(∃ z s, …) ↔ k % 2 = 0` and
   `returnMask u v x ↔ ∃ s, labelDifference u v ⟨x, s⟩ = 1`) are checked as Lean EXAMPLES in two conformance files
   (the session's and yours) and are NOT declarations of the library; whether an obligation of the commission
   remains ("any unresolved obligation" — say plainly that the four statements are proved as fixed, or, if
   you see a difference between a proved statement and the commission's words, state it here instead); that
   section 6 supersedes three wordings of the paper audit, as the commission asks, and that this supersession is
   TEXT with citations; what stays open, in the commission's words
   ("At each shortest-gap tuple the remaining P3 question is whether admissibility forces k even."
   "Neither the parity formula nor the support exclusion alone settles P3."); that the work is one local
   commit on the new branch in an isolated linked worktree (no hash: the report cannot hold the hash of the commit
   that adds it; no path outside the repository).
2. `## 2. Starting point` — the baseline commit and its sole parent, the toolchain, the branch, and that the work
   was done in an isolated linked worktree of the repository at the accepted commit, as the commission asks
   ("Use a fresh local proof branch at the exact accepted commit in an isolated linked worktree for this commission."):
   items A2 to A5 of `P4/session_figures.txt`; the commission's sentence on the independent review, QUOTED
   ("The independent review accepts the main paper deductions at a3d09ee7552b9c49e2bb9e47fb9b5db48547c471, sole parent 757cc56e45ef3dccad6243ed64e2ae40917d91c4, with three wording corrections below."),
   with the plain statement of who has seen that review, by party: you have not; for the session, item A1 says what
   it received and when — say exactly that and no more, and say that this report relies on the commission's own
   words for what the review holds; the paper source of target A, `docs/m2_p3_north_edge_history_forcing_audit.md`
   (its section 6 states the lemma, lines 124 to 137; its section 3, items (4) and (5), derives it) — a PAPER
   audit by that document's own standing (quote one sentence of it that says so, with a tag); the commission's
   own instruction on it ("Treat its new deductions and the review argument in §2 below as proof proposals to check.");
   the verbatim record; the source snapshot: the seven new files with lines, bytes and sha256 (the two modules and
   the five driver files), as a table whose rows have the shape `` | `path` | lines | bytes | `sha256` | ``; no
   existing file changed.
3. `## 3. The four theorems and their contracts` — the four public names and their modules, and the TWO import
   paths (`TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit` for A, B, C and
   `TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs` for D: say, from the import lines, that neither
   module imports the other and that the repository's root module imports neither); for each theorem the
   hypotheses exactly and in order and the conclusion in one line; then the elaborated statements VERBATIM in ONE
   code block, copied by script from
   `REC/focused_last_visit_support_arcs/plateau_last_visit_support_arcs_theorem_statements.txt` (say that this is
   Lean's own print, with fully qualified names and proof terms printed). Then, in prose: the commission's
   notation, QUOTED by script
   ("Write σₘ = lapIter m Parity.blank, Tₘ = tiling σₘ, hₘ(p) = historyParity Parity.blank blank_blockAligned m p, and t(i) = returnTime Parity.blank blank_blockAligned.finiteRotorSupport i."
   "For targets A–C take u v : Nat, u % 2 = 1, v % 2 = 1, u < v and BlankReturnDataEq u v."
   "Prescribe c : Cell with exactly the F1 conjunction, writing F = walkFootprint Parity.blank (t u) (t v):"),
   its conjunction as a code block copied by script from the verbatim record (the commission's line 13), then
   "Write qS = ⟨c, Side.south⟩, qN = ⟨(c.1, c.2 + 1), Side.south⟩." and the abbreviation Last(k) as a code
   block by script (the commission's lines 17 and 18), with
   "Use the following abbreviation only to read this prompt. Write its three clauses out in the contracts."
   Say how the statements write all of this out: no definition is declared for the conjunction, for qS, for qN or
   for Last(k) (the modules declare theorems only); in B and C the three clauses of Last(k) are written out as ONE
   hypothesis, a conjunction of the three clauses in the commission's order (a decision of the session, item B2);
   in A they are the first three conjuncts under the existential, exactly as the audit's lines 124 to 137 have
   them (items B3, C2). Then the commission's sentences on the contracts, one by one, each QUOTED and answered from
   the statements:
   "A. Prove topRight_cell_north_history_eq_natParity_last_pass exactly as proposed in the audit, lines 124–137:"
   "B. For every prescribed k : Nat satisfying Last(k), prove Exchanged σₖ c."
   "C. For every prescribed k : Nat satisfying Last(k), prove" (with the commission's line 30 as a code block);
   "A supplies its own witness."
   "B and C apply to any qualifying k without assuming exchange, the history value or passage through a specified side."
   "For all three, use F1's full scope without ρ, FirstSinglePass, a gap condition, a slide hypothesis or terminality."
   "Last(k) concerns visits to the cell c." "The existing LastContact concerns an entire component."
   "The final lap visiting c can use the south side even if no earlier lap carried qN."
   "The formula concerns the actual counters at t(u)."
   "D. Keep odd u and v, u < v and BlankReturnDataEq u v. Add ρ : Nat, FirstSinglePass u v ρ and v = u + ρ + 3."
   (with the commission's lines 40 and 41 as a code block);
   "This is global over the lattice." "Omit c and its top-right hypothesis entirely."
   "Allow both slide outcomes, every admissible ρ, either history value, and both possibilities for whether the two arcs lie on the same base curve."
   "In particular, assuming returnMask u v x would make this target trivial and would lose the case at issue."
   For D say two things plainly: its hypothesis `u < v` is named `_huv` in the source because the proof does not
   use it (it follows from `v = u + ρ + 3`), the commission prescribes it and it is part of the theorem's type as
   fixed — keeping that name is a decision of the session (item B4); and D has no hypothesis on `returnMask`, on a
   slide, on a history value or on curve connection.
   Then `### 3.1 The contract examples` — the commission:
   "Write independent Lean examples importing the public theorems." "Check the exact four types."
   "Extract k once from A and apply B and C to that witness."
   "Under the shortest-gap hypotheses combine A with the accepted F2 (GapThreeCriterion.lean:225) to check, for the same c and k,"
   (the commission's lines 53 and 54 as a code block) "The visit is to z."
   "Also derive from D and admissibility, at arbitrary x, the contract example" (line 58 as a code block)
   "Use arc constancy to pass from an arbitrary side to its entry representative."
   "Capture the examples, their results and the fully elaborated public signatures."
   Say what each of the TWO conformance files is, who wrote it and when, and what each of its examples checks
   (item C1 for the session's file: which example answers which of these sentences; your own file by your logs);
   say in one plain sentence, set apart, that every item of this subsection is an `example` in a file OUTSIDE the
   library, elaborated by the pinned Lean against the compiled modules, and that none is a declaration of the
   repository: the four public theorems of this section's head are the only public declarations this milestone
   adds. Say which inherited declarations the two derived examples use (F2 by `path:line`; for the mask example
   `labelDifference_admissible`, the field `arc_constant`, and what passes from a side to its entry
   representative), from the files as displayed by you now.
4. `## 4. Proofs of A, B and C` — the route against the commission's line 34, sentence by sentence, each QUOTED
   sentence followed by the line(s) of `LastVisit.lean` where it happens and the inherited declaration used (name,
   path, line, displayed by you now):
   "One route proves B and C first."
   "Footprint membership, W_visited_iff, W_returnTime_visited and equal visited sets put c in the visited set at u."
   "Use visited_gammaCells and exists_greatest_below (Parity/ContactIndex.lean:64,102) with gammaCell_iff to obtain k."
   "Zero visits on k < m < u preserve the symbol from k + 1 to u."
   "F1 (PlateauNorthEdgeHistory/ColumnHistory.lean:206) gives evenness at u."
   "A single pass at k must therefore start on an odd symbol, and a double pass exchanges automatically (Parity/Lap.lean:153)."
   "Use historyParity_succ_gammaCell (Parity/ContactParity.lean:137) and historyParity_blank_const_off_gamma (PlateauFirstContact/Bounds.lean:69) for all four sides."
   "Account for the empty intervening interval k + 1 = u."
   "Obtain A using the south instance and F1 at the same c."
   For each private helper give its statement verbatim in a code block by script and the argument in two to four
   sentences. Say which hypotheses each step uses (only what the source shows), where each value is READ (which
   lap's symbol, which return's counter), where the proof departs from the commission's route (your hand-back 1
   listed departures: state each), and the audit's own derivation it corresponds to (section 3 items (4) and (5),
   tagged quotations). Say that the commission's instruction was to CHECK the audit's deductions as proposals, and
   what the check found: whether any step of the audit's derivation needed a repair (your hand-back 1 said none:
   say only what you can support line by line).
5. `## 5. Proof of D` — the commission's argument, sentence by sentence, each QUOTED and followed by the line(s)
   of `SupportArcs.lean` and the inherited declaration used:
   "Check this argument."
   "For any fixed half-edge with δ = 1, labelDifference_zero_on_gamma (Bounds.lean:93) excludes carriage on every lap u through r inclusive."
   "The remaining laps before v are r + 1 and r + 2."
   "The actual history update forces carriage on exactly one of those two."
   "The private onGamma_succ_xor_succ_succ in PlateauFirstContactVisitCount/ShortestGap.lean:303–338 gives the general argument."
   "Derive any required helper in the new module using accessible declarations."
   "The public top-right specialisation alone has insufficient scope."
   "Apply this to both fixed entry sides under the negated conclusion."
   "They depend on the colour of x and count its two arcs in every tiling (Parity/Symbols.lean:84, Parity/Lap.lean:70)."
   "Each contributes exactly one visit across the interval, including when both contribute on one lap."
   "Thus σᵥ x = σᵤ x + increment 2, contradicting rotor equality by rotorOf_add_two and switchRotor_ne."
   "Keep the counts in Nat until passing to the symbol increment."
   "The earlier not_changeMask_of_both establishes cancellation in the mask and by itself leaves the simultaneous-support case open."
   Say what the check found (whether a step needed a repair); which two private helpers of an accepted module are
   proved again, with statement and proof unchanged, and where each original stands (item C4 gives the session's
   line-by-line comparison and the true line range of the second, 303 to 339, against the commission's citation
   303–338: say both figures and that the module's documentation names both); for each further private helper its
   statement verbatim in a code block by script and the argument in two to four sentences; how the case
   "including when both contribute on one lap" is covered (which helper, which lines; the counts stay in
   `Nat` up to which line); that the proof uses neither `returnMask`, nor `not_changeMask_of_both`, nor the
   hypothesis `u < v` (check the source for each name before you write it).
6. `## 6. Three wordings of the paper audit superseded, and what stays open` — open the section with three plain
   sentences: the audit is `docs/m2_p3_north_edge_history_forcing_audit.md` at the baseline (the file equals its
   blob at a3d09ee7: check that with `git hash-object` against `git rev-parse a3d09ee7:<path>` and say so; the
   same for its instruction record `docs/m2_p3_north_edge_history_forcing_instruction_verbatim.md`); neither file
   is changed by this milestone; where the audit and this section differ, THIS SECTION HOLDS. The commission:
   "Supersede the following three wordings in the new report, leaving the audit and its instruction record byte-for-byte intact."
   Notation of this section: as the audit's (A is its set of laps before u that carry qN; r = u + ρ; y a
   first-contact witness), said once. Four subsections. In each of the first three: (a) the SUPERSEDED wording as
   a TAGGED quotation with its line (read the audit's line in full and quote the sentence or sentences that the
   commission's wording replaces: for line 68 the sentence that begins `Under P3, A has an odd number of
   elements`; for line 86 the sentences `No conjunct forces them:` up to the colon and
   `No further constraint forcing the count was found.`; for line 102 the clause
   `Both sides of that arc are first carried by the lap r + 1`); (b) the commission's wording, QUOTED by script;
   (c) why, with the sources cited by `path:line` and each cited line displayed by you now; (d) what does NOT
   change in the audit's argument at that place.
   `### 6.1 Line 68: when an earlier carrying lap exists` — "Under odd north-edge history, the set A of earlier laps carrying qN is nonempty." (commission line 64)
   "A carrying lap strictly before max A exists exactly when |A| ≥ 3, since |A| is odd." (commission line 64)
   "When |A| = 1, its sole element already supplies a carrying lap before u." (commission line 64)
   Sources: what makes the label the parity of the number of carrying laps (the definition of `historyParity`
   and the update laws that sections 4 and 5 cite), so that an odd label gives |A| odd and hence nonempty. Say
   precisely what the old sentence left unclear (earlier than WHAT: than u, or than the last carrying lap).
   `### 6.2 Line 86: no derivation found is not independence` — "“No derivation from the conjuncts examined here forces the parity of the column count.”" (commission line 65)
   "The audit leaves logical independence unproved." (commission line 65)
   Say exactly which claim is which: the audit examined named conjuncts and found no derivation among them — a
   statement about what was examined; "no conjunct forces them" reads as a statement that no derivation EXISTS,
   which the audit does not prove; whether the conjuncts force the parity or leave it free is not established,
   there or here. Never write "cannot be derived" or "independent" as a result.
   `### 6.3 Line 102: "first carried" is relative to u` — "The two sides of the support arc of a first-contact witness y are first carried on or after u by lap r + 1." (commission line 66)
   "Their label 1 at u already entails earlier carriage before u." (commission line 66)
   Sources: `labelDifference_zero_on_gamma` (no carriage on the laps u to r for a half-edge with δ = 1) and the
   label's definition as a counter parity (label 1 at u needs an odd, hence positive, number of carrying laps
   before u). Say that the old clause, read without "on or after u", would contradict the same line's "label 1 at
   u".
   `### 6.4 What the results leave open` — the commission:
   "Explain exactly what the results leave open."
   "At each shortest-gap tuple the remaining P3 question is whether admissibility forces k even."
   "Neither the parity formula nor the support exclusion alone settles P3."
   "Leave the full visit-count classification, longer-gap forcing, general column-count formalisation, base-anchor and terminal reachability audits for later."
   "Make no existence claim about admissible pairs."
   Explain in your own words, exactly: A gives h_u(qN) = natParity (k + 1) for the last lap k < u that visits c;
   with F2 (kernel-checked at the baseline) the visit of F2 holds if and only if k is even — as a Lean EXAMPLE of
   the conformance files, not as a theorem of the library; so P3 (odd north-edge history at every shortest-gap
   tuple) is the statement that k is even at every such tuple, and nothing here proves or refutes it; D excludes
   a cell with both entry sides supporting and so makes the mask equivalence of the commission's line 58 hold (as
   an example); D says nothing about the parity of k. List what is NOT claimed: which parity k has at any pair;
   whether the visit holds or fails at any pair; anything at a gap other than v = u + ρ + 3 for D or for the
   criterion example; no visit-count classification; no column count; no base anchor; nothing for the terminal
   question; no statement that a pair satisfying the hypotheses exists.
7. `## 7. Verification` — five short subsections:
   `### 7.1 Builds` (the commission: "Build each new module explicitly and run the repository build serially on the M2."
   — your explicit builds and compiles of the two modules in Phase 1 and after the documentation correction of
   Phase 2, the new driver's own builds in its run of record, the repository build of record of Phase 3:
   commands, times, exit statuses, job counts from your logs; that the repository's default build target does
   not include the new modules, which is why they are built explicitly — only what your logs show; warnings: none
   or which; that the machine was shared with another party's builds during the round (item A6), so durations
   say nothing about the proofs);
   `### 7.2 The statements against the contracts` (items B1, C1 to C5: the targets fixed before the first brief;
   the session's conformance file; the printed types against the fixed targets; and your own conformance
   results, by your logs);
   `### 7.3 The focused driver` (the commission:
   "Provide fresh focused verification material following the accepted north-edge milestone, including its archive guard, source scan, exact-signature and audit checks, and targeted controls."
   "Inventory every new proof-module constant, including private and generated declarations, by exact kernel identity, kind and defining module."
   "Compare against an independent inventory of the compiled environment."
   — what the five files are, one or two lines each, and how each was made from the files of
   `scripts/plateau_north_edge_history/` (which by replacements and which otherwise — only what your logs show),
   with the differences named; the run of record: start,
   end, exit, last line; the inventory: the total and its parts by kind of name and by module, with a table of
   all declarations — index, kind, defining module, name, dependencies — made by script from the run of record's
   files, and where the kernel identities are; that every dependency is one of propext, Classical.choice and
   Quot.sound; "Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts." — the source
   scan and what it excludes; the controls: how many, and that each behaved as required or was a "report" item,
   from your results file; items E1 to E3; the LIMIT that your added control C23 shows — the checker's rule W9
   accepts a public generated constant under a target, as the accepted model's rule does, and the two modules
   have no such constant (item C3): say it plainly, as a limit of the driver and not as a defect found in the
   modules; that the descriptive comment in the shell driver's header and in line 4 of `TheoremStatements.lean`
   was replaced after Phase 2: the wording that the Phase 2 brief prescribed was wrong about D (the session's
   failure 19); the session's first two corrected wordings were stopped by your adversarial readings before any
   edit (its failures 21 and 22); its third corrected wording was applied in Phase 2d; only those comment lines
   changed, and these ran on the final bytes: your development run 2, your two shell controls, the run of
   record);
   `### 7.4 The exporter and nanoda check` (the commission:
   "Export the complete dependency closure from an isolated snapshot of the final sources, match the export to the compiled declarations and run pinned nanoda allowing only propext, Classical.choice and Quot.sound."
   "Include valid, ill-typed and forbidden-axiom fixtures and a rejected proof-body mutation for each public target."
   "Preserve commands, statuses, hashes and a complete evidence manifest."
   — items D1 to D7, in your own words but with the figures as given; say exactly what kind of independence it
   has and has not; which inventory was obtained independently of which; that the chain ran TWICE (a development
   run on the bytes of hand-back 1, the run of record on the final bytes) and which run is the run of record);
   `### 7.5 The eight inherited drivers` (the commission's paragraph, its line 74, QUOTED by script, and its
   mapping as a code block copied by script from the verbatim record (the commission's lines 76 to 83); the eight
   runs, each once: start, end, exit, last line, line count; the fourteen and seven times five outputs — 49 files
   — identical to their blobs at a3d09ee7 under `docs/m2_north_edge_history_shortest_gap_evidence/`, by your
   comparison and by the session's, items F1 and F2; the disposable checkout: what it is, who made it and how,
   what it holds and what it does not, item F3; how the runs were started and their times; that the comparisons
   were made before any copy was staged, and that copies are placed in the evidence folder with their digests;
   the new theorems' own evidence is `focused/` (the new driver's run of record) and `nanoda/` (the session's
   export-and-check), named apart from the eight inherited runs).
8. `## 8. Preservation` — the baseline lists of the worktree and that every check found them unchanged (item G,
   and your own `shasum -c` runs): the commission's totals, QUOTED
   ("Make one additions-only local commit on the new branch, limited to the new proof modules, focused verification material, one report and this commission verbatim."
   "Preserve all 12,380 inherited paths including 838 Lean files, frozen M6, 1,321 docs/m6_* paths and 11,617 files in 117 prior archive directories."
   "Add nothing inside any prior archive."); the original checkout, by party: you never touched it (say
   what your logs show and no more); the session's read-only checks of it, item G2, with the commission's
   sentences QUOTED ("Leave the original checkout, branch selection, index and build products alone."
   "Report only the count and digest for that baseline." "Report extras by aggregate count only."):
   count and digest only, the extras by aggregate count only, exactly as item G2 gives them. What is new: the
   record, the two modules, the five driver files, the evidence folder, this report. The comparison of the
   COMMIT's tree with its parent by path, mode and blob
   ("Verify the sole parent and compare full trees by path, mode and blob.") can only be made after the
   commit: say that it is the session's check after the commit, reported to the author, and that this report
   cannot contain it; the last recheck of the private baseline before the commit is recorded in the evidence
   folder (`orchestrator_checks/`), not here.
9. `## 9. Limits, failures and unverified claims` — by party and exhaustively from the logs: (a) the commission's
   obligations: go through its opening, its sections 1 to 4 and its last paragraph and say for each obligation
   whether it is met, and by what; where one is met in another form than the commission's words, say so (the
   branch ref and the worktree registration that creating the linked worktree added to the repository's shared
   git directory, item A5; a focused driver directory under `scripts/` counted among the
   "focused verification material"; the disposable checkout as a local clone of the worktree with the new files
   copied in and a copied build directory; Last(k) as one hypothesis; `_huv`; two private helpers of an accepted
   module proved again in `SupportArcs.lean`; the nanoda chain run twice; the three corrections carried as report
   text with citations; the derived contract propositions as examples); (b) what the driver does not establish
   (your own list); (c) the nanoda check's standing (the heading of item D); (d) your own breaches and failures
   of ALL phases with counts from your logs, and whether your context was compacted during the round — BY PARTY:
   what you saw and when (your own note), and what the session counted in its copy of your record (item H); where
   the two differ, state both, each under its party, and reconcile nothing
   (item H gives the session's counts: compare, and report a difference
   instead of adjusting), and the session's own list by reference to `process/my_failures.txt` with its item
   count; (e) what nobody verified: the proofs of inherited theorems were not re-read (they are kernel-checked
   through the build and re-checked by nanoda as dependencies); the independent review's own text beyond what the
   commission says of it (by party, as in section 2); the paper audit's deductions beyond those that the four
   theorems formalise and beyond the three wordings of section 6; executable behaviour; (f) no stage evaluation
   ("No stage evaluation anywhere, including scratch, #eval or #reduce."): say what was checked for that and
   by whom — only what a log shows.
10. `## 10. Evidence map` — the paths a reader needs, in a short list: the record, the two modules, the driver,
   the evidence folder's parts (section 3 below), and the commands that re-run the checks (the usage lines of
   the verifier and of the eight focused drivers), each into a NEW destination.

Rules for the text (each sentence is checked against a log or a source line before it is written):
- A number, a time or a digest goes into the text only from an output you saw (yours) or from
  `P4/session_figures.txt` (the session's). Every time carries its date. Who did what is said by party ("the
  subagent", "the orchestrating session"); no blanket sentence about conduct ("no rule was broken", "everything
  was verified").
- "Kernel-checked by the pinned Lean" only of what `lake` or `lean` compiled without error in your own runs: the
  four public theorems, their private helpers and the generated auxiliaries. "Checked by nanoda" only by the
  session's figures. Of the conformance examples say "checked as Lean examples" and never "proved in the library"
  or "a theorem".
- Never a sentence saying or implying that an admissible pair exists, that a pair reachable from blank was
  exhibited or excluded, that k is even or odd at an actual pair, that a visit holds or fails at an actual pair,
  that a history label has a stated value at an actual pair, that a cell with a supporting side exists at an
  actual pair, or that anything follows for a base anchor or for the terminal question; never say that P3 is
  "nearer", "almost" settled or "reduced to" something easier. Never turn "necessary" into "sufficient", and
  never write "cannot be derived" or "independent" where the sources support only "is not established here".
- Never call the nanoda check "independent" without saying of what; never present it as a third party's.
- Statements are quoted verbatim (by script) or described as "in words"; a paraphrase is never set as a
  statement. A quotation outside a code block and outside a block quotation is TAGGED: `«text»[C:<n>]` or
  `«text»[C:<n>-<m>]` for the commission, where the numbers are lines of the verbatim record
  `docs/m2_last_visit_support_arcs_instruction_verbatim.md` (106 lines; the commission is its lines 14 to 106, so
  line n of the commission is line n + 13 of the record), and `«text»[M2:<repository path>:<n>]` or
  `«text»[M2:<path>:<n>-<m>]` for a file of the repository (a document, a Lean file, a script). The text between
  the guillemets, white space collapsed, must occur in the named line or lines (joined by single spaces). I check
  every tag with a script of my own that shares no code with yours. Check them yourself with a quotation-check
  script over the whole text and keep its output as `A/final/quote_check_main_text_v1_out.txt`. Every citation of
  a declaration by `path:line` is written `` `name` (`path/File.lean:N`) `` and is checked by a further script of
  yours (the cited line holds the cited name); keep its output as `A/final/cite_check_main_text_v1_out.txt`.
- No commit hash of this milestone, no "pushed", no "tagged", no future tense about what the author will do. No
  path outside the repository (the worktree's location and the original checkout's location are not written:
  say "the isolated worktree" and "the original checkout"), no agent id, no e-mail address, no name of any file
  of the original checkout that is not tracked at a3d09ee7, no file counts of the evidence folder (the README and
  the manifest carry those).
- In prose use c (the prescribed cell), qS, qN, k, x, r = u + ρ and δ as the commission does; where a quoted line
  of the audit or of a Lean file uses another name, say so once.
- Reading: beyond the earlier briefs' permissions you may read, in this phase,
  `docs/m2_p3_north_edge_history_forcing_audit.md` in full and its instruction record's hash (not its text
  beyond what you need for the hash); the declarations that sections 3 to 6 cite, each in its named file around
  the cited lines; sections 7 to 10 of `docs/m2_north_edge_history_shortest_gap_report.md` as the model for
  sections 7 to 10 here (find their line range with `grep -n '^## '` on that one file); `REC` and the fourteen
  outputs in `CK`. Nothing else under `docs/` beyond the earlier lists. The six Replay modules stay closed; no
  wildcard or directory in a content command under `TurmiteLean/`.

## 3. Task B — your staging tree (in scratch; nothing placed)
Prepare the files of YOUR work for the evidence folder, as a tree `A/stage_1/place/` holding them at their
repository-relative paths, and a map `A/stage_map_1.tsv` (one line per file: repository-relative path, TAB, the
absolute scratch source; byte copies, mode 644). `EV` = `docs/m2_last_visit_support_arcs_evidence`. Destinations:
- `EV/` itself — the FOURTEEN outputs of run 1 under their names, byte copies from
  `CK/docs/m2_last_visit_support_arcs_parity_outputs/` (the commission has the comparison come
  "before copying results into the new evidence:" — your comparison of Phase 3 came first);
  `EV/verify_parity_output.txt` (the byte copy of `A/record_parity_run.txt`); `EV/parity_run/` — `start.txt` and
  `end.txt` (your exit file) of run 1;
- for each of the seven inherited focused drivers, with `<destination>` and `<tag>` as in the Phase 3 table
  (`focused_f2_f3`/`f2f3`, `focused_top_right_cell`/`trc`, `focused_lower_row_separation`/`lrs`,
  `focused_south_support_side`/`sss`, `focused_first_contact_visit_count`/`fcv`, `focused_all_gap_sharing`/`ags`,
  `focused_north_edge_history`/`neh`): `EV/<destination>/` — the five files of `REC/<destination>/`, under their
  names; `EV/<destination>_run/` — `start.txt`, `end.txt` and `focused_run_output.txt` (the byte copy of
  `A/record_<tag>_run.txt`);
- `EV/focused/` — the five files of `REC/focused_last_visit_support_arcs/`, under their names (the new theorems'
  checks, recorded separately); `EV/focused_run/` — `start.txt`, `end.txt` and `focused_run_output.txt` (the byte
  copy of `A/record_lvs_run.txt`);
- `EV/repository_build_run/` — `start.txt`, `end.txt` and `build_output.txt` (the byte copy of
  `A/record_build_run.txt`);
- `EV/subagent/phase1/inventory_out_2.txt` — the output of your inventory on the bytes of hand-back 1
  (`A/inventory_out_2.txt`), and `EV/subagent/phase2/inventory_out_3.txt` — the output of your inventory rerun
  after the documentation correction (`A/inventory_out_3.txt`), each under exactly this path: the session's
  nanoda README cites both;
- everything else under `EV/subagent/`, in subfolders of your choice (`logs/`, `phase1/`, `phase2/`,
  `driver_development/`, `controls/`, `runs_of_record/`, `phase4/` or similar): your logs (clock, steps, conduct,
  failures); the preflight, status and baseline-check outputs of every phase; the build and compile logs; your
  conformance files and their outputs (the failed first run too); your inventory files and their outputs; your
  scans and helper scripts; your drafts of the two modules as first placed and the record of the documentation
  correction (old bytes, diff); the script that made the driver, its replacement table and the diffs against
  the model; the development runs' outputs and ONE digest listing of each development destination in place of
  its files (the run of record holds the same bytes); the controls: the generator script, the commands and
  results files and ONE digest listing of the control inputs in place of the tampered copies themselves; the
  Phase 3 tables, listings, comparison outputs and scripts.
- The full listings of your `shasum -c` runs over the tracked list are NOT placed. Place instead, beside where
  each would lie, one summary file for each (the listing's name with `_summary` before `.txt`), written by one
  script: the command as run, its start and end from your clock, the number of lines, the number of lines ending
  in `: OK`, the number of other lines, and the sha256 and size of the full listing.
- Never staged: any file that holds an agent id, an e-mail address, or a name of a file of the original checkout
  that is not tracked at a3d09ee7 (by your account you never listed that checkout, so you should hold none: say
  so, or say what you hold). Paths of the worktree and of the scratch folder inside your logs and run outputs
  are not a reason to leave a file out, and no log is edited to remove one.
- Naming: only `[A-Za-z0-9_.-]` in names; no destination ends in `.lean`, `.olean`, `.ilean` or `.ndjson` (append
  `.txt`); no name contains the two words that the first brief's rule on scratch names excludes; no link; no
  empty file unless it is evidence that an output was empty (say which). The report's text versions and its
  checks are added in a later phase, not now. Your log files are copied LAST, each closed by one line that says
  that the placed copy ends there, with the clock reading.
Then `A/stage_1/MANIFEST.txt`: sha256, size, repository-relative path, source, one line per file, the fields
separated by two spaces; and a listing of what you left out and why (`A/stage_1/left_out.txt`).

## Steps
0. Preflight, read-only: `date -u`; the digests of this brief and of the two other files of `P4` (given in my
   message; STOP if one differs); HEAD, branch, the status of the worktree (3 lines); nothing staged; the seven
   frozen digests; a listing of `CK/docs/m2_last_visit_support_arcs_parity_outputs` (the fourteen files) and of
   the eight destinations under `REC` (five files each).
1. Read `P4/session_figures.txt` and `P4/my_failures.txt` in full. Every figure of mine that you cannot reconcile
   with your own logs is a finding: report it, do not adjust.
2. Task A. Count the prose words and the longest line outside code blocks, tables and block quotations. Run your
   quotation check and your citation check.
3. Check your text against your logs once more, sentence by sentence, and list in `A/final/claims_v1.txt` every
   number, time and digest of the text with the file it comes from.
4. Task B, the logs last.
5. State check, read-only: status (3 lines, unchanged), nothing staged, `diff --stat` empty, the seven digests.

### STOP conditions
Rule 12 (a harness refusal: stop at once, no retry in any form). A digest of step 0 differs. The status shows an
entry that this brief does not expect.

## Hand-back 4 (final message; short)
First line `PHASE 4 COMPLETE: first version written; staging tree prepared; nothing placed` or `STOPPED: ...`.
Then: the text's path, prose words, lines, sha256; any section where you could not say what the brief asks, and
why; any place where a proved statement or the proof departs from the commission's words; any sentence of section
6 that the brief asks for and that you find stronger than its sources (do not write it: report it); every figure
of mine that you could not reconcile with your own logs (do not adjust: report); the staging tree (files, bytes,
the folders, what was left out); the state check; every failure, breach and harness display with its dated clock
reading, with your three counts (messages with more than one tool call; commands with a relative repository
path; commands with a second `cd`); whether your context was compacted; what you did NOT do.
