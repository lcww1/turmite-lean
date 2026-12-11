# Brief — M2: the north-edge history criterion at the shortest strict gap — Phase 4 (the report's first version; your staging tree; nothing placed)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules 1
to 16) and the briefs of Phases 1b, 2 and 3 stay in force with the changes stated here. This brief is
`P4/brief_neh_phase4.md`, `P4` = `/private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_phase4` (read-only; it
also holds `session_figures.txt` and `my_failures.txt`). The commission wins over every brief. Nothing here authorises
a push, a tag, an amend, a change of any file in the repository, staging, a commit, a run of Lean, Lake, a verifier or
a driver, or any network use. **In this phase you write NOTHING into the repository and you start NO Lean, Lake,
verifier or driver process**: every file you make lies under `A`
(`/private/tmp/claude-501/s/287161708042/scratchpad/neh`). ONE tool call per message, as before.

**Findings and decisions are TEXT.** Whatever you find wrong in a text or a figure of mine comes back in your
hand-back and in no file. If the harness refuses a tool call: stop, do not retry, do not rename, and hand back what
you have, with the refused content between `=====BEGIN <path>=====` and `=====END <path>=====` lines.

## 1. What stands after Phase 3
Every clock time in this brief is GMT on 2026-12-10 unless it carries the date 2026-12-11.
- Phase 3 is ACCEPTED. By your start and exit files, which I read, the eight runs of record and the repository build
  each exited 0. By my own comparison the fourteen and the six times five outputs are identical to their 0145710d
  blobs and to the working-tree files, and the new driver's five outputs are identical to your development run's
  (items F1 to F3 of `P4/session_figures.txt`). I have no finding on the runs.
- What Phase 3 showed, and what the report must say plainly (items F3, F4 and F6): in the eight runs and in the
  repository build Lake compiled NOTHING. Every Lake job in them was a replay of build products that existed before:
  in the repository those of your Phase 1b (the two modules' compiled files are of 23:12:24 and 23:12:34), in `CK`
  my copy of the repository's build directory. The fresh compilations inside the runs are the scripts' own
  `lake env lean` calls. The accepted verifier's `toolchain.txt` has another format than the focused drivers' (159
  against 106 bytes); the verifier's and the six inherited drivers' are identical to their baseline blobs.
- Your three reported breaches of Phase 3 (your entries (10), (11) and (12)): each is in my copy of your record as
  you describe it (item H: the `rev-parse` on the checkout at 23:43:19, the `echo` at 23:45:20 while run 1 was
  pending, the message with two tool calls at 23:49:06). By their submitted inputs none of the four calls writes
  outside your scratch folder, and my check of file times found no file written in the repository during the runs
  (item F4). They go into the report's section 9 as yours, with your clock readings. The rules stand unchanged:
  ONE tool call per message.
- My script audit of your Phase 3 record (item H): no command with a second `cd`, no error-flagged result; 9
  commands name a repository path in relative form (the launch of run 1, the seven launches of runs 2 to 8 and one
  steps-log entry in its text), none writing to such a path by the audit's test. Give your own counts from your
  logs in the report, and report a difference instead of adjusting.
- COMPACTION. Your hand-back 3 says that the harness reported a compaction at the start of Phase 3. My copy of your
  record holds no compaction mark and no compaction summary; it holds two `attachment` records whose field `reason`
  reads `compaction`, each directly after a message of mine to you (item H gives the stamps and my reading, which
  the record does not establish). I cannot say whether your context was compacted. In the report give your account
  as yours and my finding beside it. You re-read the brief and the rules: that was right. If you see such a notice
  again, log it with its clock reading and re-read this brief and the rules before the next command.
- My state check after Phase 3 (23:53:39): HEAD is the baseline on the milestone branch; 20 status entries, the
  author's 17 and three of this milestone; nothing staged; the three baseline lists unchanged.
- After your hand-back I compared the compiled files of the two modules in the repository with those of my fresh
  build of the snapshot, constant by constant (item D9): 10 of 10 and 8 of 8 identical.
- The seven frozen files stay FROZEN at the digests given in the Phase 3 brief (rehashed by me at 00:05:51 on
  2026-12-11, with the verbatim record: all eight unchanged).
- `CK` (`/private/tmp/claude-501/s/287161708042/scratchpad/neh_checkout`) holds, in
  `docs/m2_north_edge_history_parity_outputs`, the fourteen outputs of run 1; `REC`
  (`/private/tmp/claude-501/s/287161708042/scratchpad/neh_record`) holds the seven destinations of runs 2 to 8, five
  files each. Both are read-only for you from now on. The repository holds NO evidence folder yet.
- A trap for Task B: the scratch root itself begins with `/private/`, so a pattern such as `*/private/*` matches
  EVERY path under it. Leave your `A/private/` folder out by its full path prefix.
- Decisions of mine that the report states as the session's: item B2 of `P4/session_figures.txt`; the disposable
  checkout as a clone with a copied build directory (item F6); the nanoda chain run twice (item D1); the Lean
  examples K1 to K6 for the two corrections, written as scratch examples and not as library theorems (item C8).
- `P4/my_failures.txt` has nine items. Items 7 to 9 are new since Phase 3: two tools of mine that failed or listed
  too little on their first call, and four sentences of my first filled Phase 3 brief that I corrected before the
  brief was issued (you received the corrected brief only).

## 2. Task A — the report, first version (in scratch)
The commission's hand-back sentence: "Hand back the commit and parent, public import path and exact types, both corrections, kernel and control results, inherited comparisons, preservation totals and any outstanding obligation." Its opening:
"In the new report, carry forward the two review corrections below."
Its section 2: "Explicitly supersede these parts of the audit in the new report. Cite the baseline lines and supporting declarations. Keep the original audit and its instruction record byte-for-byte."
And its section 3: "Add the new proof sources, verbatim commission, one report and focused verification material in one additions-only local commit."

Write `A/final/main_text_v1.md` (create `A/final/`). It will be placed in a later phase as
`docs/m2_north_edge_history_shortest_gap_report.md`. Plain Markdown; lines of at most 118 characters outside code
blocks, tables and block quotations. Length: all ten sections together aim for 3,600 to 4,800 prose words, hard limit
5,400 (count with a script; code blocks, tables and block quotations are not counted). Sections, in this order, with
these headings:

1. `## 1. Status` — six to eight sentences: what is now kernel-checked by the pinned Lean (TWO public theorems, their
   names and modules: `topRight_cell_even_and_south_history_eq_north_history` in `ColumnHistory`, the commission's
   F1, and `topRight_cell_visit_iff_north_history_odd_of_gap_three` in `GapThreeCriterion`, the commission's F2);
   that the second applies the first (say only what the sources show); that both are CONDITIONAL on their hypotheses
   and say nothing about whether a pair with those hypotheses exists, nor whether either side of F2's equivalence
   holds at any pair, nor which value either history label takes at any pair; that with the existing public
   `topRight_cell_ne_first_contact` both theorems are applied to that theorem's own cell in a Lean example of the
   session's contract file (item C1 of the figures) and in yours; whether an obligation of the commission remains
   ("any outstanding obligation" — say plainly that both statements the commission
   asks for are proved as fixed, or, if you see a difference between a proved statement and the commission's words,
   state it here instead); that section 6 supersedes two parts of the paper audit, as the commission's section 2
   asks, and that this supersession is TEXT with citations, of which some deductions were also checked as Lean
   examples by the session (item C8) — no theorem of the library states them; what stays open, in the commission's
   words ("F2 gives a criterion at hypothetical shortest-gap pairs. Forcing odd north-edge history at every such pair (P3), proving Visit at all strict gaps (P), and establishing whether such a pair exists remain separate questions."); that the work
   is one local commit on the branch (no hash: the report cannot hold the hash of the commit that adds it).
2. `## 2. Starting point` — the baseline commit and its sole parent, the toolchain, the branch (items A2 to A4 of
   `P4/session_figures.txt`); the commission's sentence on the independent review, QUOTED
   ("The independent review accepts the main deductions of the paper audit at 0145710df90a1a7da935e727d1d2a663ade05bcd, sole parent de9e66fe2d18c6b47dfeeffcb2a1b62f6803e509."), with the plain statement of who
   has seen that review, by party: you have not; for the session, item A1 says what it received and when — say
   exactly that and no more, and say that this report relies on the commission's own words for what the review
   holds; the paper source of the two statements, `docs/m2_strict_gap_visit_forcing_audit.md` ((F1) is its line 126,
   (F2) its line 127; the derivations are its sections 3 and 2) — a PAPER audit by that document's own standing
   (its line 11: quote its first sentence with a tag); the verbatim record; the source snapshot: the seven new files
   with lines, bytes and sha256 (the two modules and the five driver files), as a table whose rows have the shape
   `` | `path` | lines | bytes | `sha256` | ``; no existing file changed.
3. `## 3. The two theorems and their contracts` — the two public names and their modules, and the one import path
   that gives both (`TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion`: say why one import suffices,
   from the module's import line); for each, the hypotheses exactly and in order and the conclusion in one line;
   then the elaborated statements VERBATIM in ONE code block, copied by script from
   `REC/focused_north_edge_history/plateau_north_edge_history_theorem_statements.txt` (say that this is Lean's own
   print, with fully qualified names and proof terms printed). Then, in prose: the commission's notation, QUOTED from
   the commission by script ("Use the actual blank LLRR walk. Let σₘ = lapIter m Parity.blank, Tₘ = tiling σₘ, hₘ(p) = historyParity Parity.blank blank_blockAligned m p, and t(i) = returnTime Parity.blank blank_blockAligned.finiteRotorSupport i."
   "For odd u and v with u < v and BlankReturnDataEq u v, prescribe a cell c of F = walkFootprint Parity.blank (t u) (t v) by exactly the conjunction of VisitCriterion.lean lines 182–190:"), its conjunction as a code block copied by
   script from the verbatim record (the commission's line 11), then
   "Write qS = ⟨c, Side.south⟩ and qN = ⟨(c.1, c.2 + 1), Side.south⟩. The latter represents the north edge of c from the neighbouring cell. Both history labels below are read at t(u)." and how the statements write all
   of this out: no definition is declared for the conjunction, for qS, for qN or for the visit proposition (a
   decision of the session, item B2: the modules declare theorems only). Then the commission's sentences on the
   contracts, one by one, each QUOTED and answered from the statements:
   "F1. Under just these common hypotheses, prove the conjunction"
   (with the commission's line 17 as a code block by script);
   "F1 has no ρ parameter, first-contact hypothesis, gap restriction or unvisited-neighbour premise."
   "F2. Add ρ : Nat, FirstSinglePass u v ρ and v = u + ρ + 3. Put r = u + ρ. Prove the public equivalence" (with the
   commission's lines 23 and 24 as a code block by script);
   "Use the literal cell, sides, time and base tiling above in the elaborated contract."
   "Accept no extra hypothesis selecting a contact, a sweep lap, a label, a slide outcome or terminality."
   "The visit is to z."
   "The incidence of ⟨z,s⟩ on the base curve imposes no requirement that the lap traverses s."
   "Write independent Lean examples importing the new public theorems."
   "Check the exact F1 type with u, v and c alone beyond its common hypotheses."
   "For F2 check both directions, and as a contract example derive ¬Visit(c) ↔ hᵤ(qN) = 0."
   "Include an example taking the witness of topRight_cell_ne_first_contact once and applying both theorems to that same c."
   "Check that the right side of F2 reads the parity of the actual counter at qN at t(u)."
   (item C1 of the figures: the session's examples, which one answers which of these sentences, and which one binds
   the cell of `topRight_cell_ne_first_contact`; and your own conformance file, by your logs — say what each of the
   two files is and who wrote it when).
4. `## 4. Proof of F1` — the route against the commission's line 19, sentence by sentence, each QUOTED sentence
   followed by the line(s) of `ColumnHistory.lean` where it happens and the inherited declaration used (name, path,
   line, displayed by you now):
   "One proof route obtains a single departure at the prescribed c."
   "Use firstSinglePass_exists internally, then topRight_cell_ne_first_contact and uniqueness from the two coordinate maxima."
   "The private helpers in PlateauSouthSupportSide/SouthSide.lean lines 89–118 give the argument."
   "W_symbols_interval and W_returnTime_symbols give σᵥ c = σᵤ c + increment 1."
   "The rotor conjunct of BlankReturnDataEq and parity_zero_of_rotor_add_one give evenness."
   "Apply return_column_symbol_flux_emod_four (Parity/VisitFluxHistory.lean:45) at L = 1 and reduce modulo two to compare the two south-edge counters."
   "At length one the upper counter remains in the formula and no boundary hypothesis is needed."
   "An equivalent proof using the public local flux identities is welcome."
   (say which of the two routes was taken). For each private helper give its statement verbatim in a code block by
   script and the argument in two to four sentences. Say which two helpers are proved again with statement and proof
   unchanged and where each stands in `SouthSide.lean` (item C4 gives the session's byte comparison; give your own
   comparison from your logs), which hypotheses each step uses (only what the sources show), where each value is
   READ (the symbols at the returns u and v; both counters and both labels at the return u, that is at the time
   t(u)), where the proof departs from the commission's route, if it does (if not, say that), and that the module
   uses no classical step of its own beyond what its dependencies bring (check the source for
   `Classical.byContradiction` before you write this; item C4).
5. `## 5. Proof of F2` — the route against the commission's line 28, in the same manner, with
   `GapThreeCriterion.lean`'s lines:
   "Use topRight_cell_shares_iff_visit and the accepted gap-three sharing, non-sharing and exclusive-alternative theorems in PlateauFirstContactVisitCount/ShortestGap.lean."
   "By topRight_cell_south_support_side and labelDifference_zero_on_gamma, qS is off the origin curves from u through r inclusive."
   "If Visit holds, its first carrying lap is r + 1."
   "If Visit fails, its first carrying lap is r + 2."
   "Use historyParity_blank_const_off_gamma on the half-open interval preceding the carrying lap, then stageCertificate_eq_history, gamma_label and originIter_eq at that lap."
   "Odd v and v = r + 3 make r even."
   "This gives the earlier label at qS in each case; use F1 to transfer it to qN and finish both directions."
   "Base the proof on accepted declarations and derive any required private helpers in the new module."
   For each private helper its statement verbatim in a code block by script and the argument in two to four
   sentences. Say that no private helper of an accepted module is proved again in this module and which steps of
   private proofs of `ShortestGap.lean` the helpers restate, by line (only what the two sources show); where
   classical reasoning enters (each `Classical.byContradiction`, by line, and what it is used for); at which returns
   labels are read (u; r + 1 or r + 2; and v through the label difference). State that qS and qN are the literal
   `⟨c, Side.south⟩` and `⟨(c.1, c.2 + 1), Side.south⟩` throughout, and that the right-hand side of F2 is the parity
   of the actual counter of qN at the time t(u) by the definition of `historyParity` (quote its definition lines
   with a tag; item C1's examples C10 and C11).
6. `## 6. Two parts of the paper audit superseded, and the scope of the result` — the commission's section 2:
   "Explicitly supersede these parts of the audit in the new report."
   "Cite the baseline lines and supporting declarations."
   "Keep the original audit and its instruction record byte-for-byte."
   Open the section with three plain sentences: the audit is `docs/m2_strict_gap_visit_forcing_audit.md` at the
   baseline (the file equals its blob at 0145710d: check that with `git hash-object` against
   `git rev-parse 0145710d:<path>` and say so; the same for its instruction record
   `docs/m2_strict_gap_visit_forcing_instruction_verbatim.md`); neither file is changed by this milestone; where the
   audit and this section differ, THIS SECTION HOLDS. Notation of this section: c is the prescribed cell (the
   audit's c★ = (a, b)), qS the audit's q★, C★ and D★ as the commission defines them (quote:
   "Write C★ for the Tᵤ curve of qS and D★ for the Tᵤ curve of ⟨c, north⟩."),
   δ = `labelDifference u v`, V_u = `visitedIter u Parity.blank emptyVisited` (the visited set at the return u).
   Three subsections.
   `### 6.1 The obstruction list` (the commission:
   "Obstruction list (§§0, 4 and 6, especially lines 85–93 and 111–113).").
   (a) THE SUPERSEDED WORDING. Identify, each as a TAGGED quotation with its line, the audit's sentences that list
   "a cell incident to C★ is unvisited at t(u)" among the conditions: the last sentence of its line 85 (from
   `Hence hᵤ(q★) = 0 if a cell incident to C★ is unvisited at t(u)` to the end of the line); the second sentence of
   its line 91 (`(N★) holds only if ...`); its line 93; the clause (S2) of its line 111; the words `Strongest new
   obstruction: (S2).` of its line 113; and the sentence of its section 0 (line 7) that begins `Conditional
   separation (NP), at its proved scope` — read that line in full and quote the sentence whole. Say in one plain
   sentence that these wordings are SUPERSEDED by (b) to (f) below.
   (b) C★ HOLDS NO UNVISITED CELL. The commission:
   "Every cell incident to C★ was already visited by t(u): δ(qS) = 1, labelDifference_admissible makes δ constant along C★, and unvisited_zero makes δ zero at every half-edge of an unvisited cell."
   "Cite Parity/AdmissibleChange.lean lines 69 and 146."
   "Thus an unvisited cell on C★ is an impossible premise."
   Give the deduction in three steps, each with its declaration cited by `path:line` and the cited line displayed by
   you now: δ(qS) = 1 (`topRight_cell_south_support_side`); δ is an admissible change of the stage field at u with
   the visited set V_u (`labelDifference_admissible`, `TurmiteLean/Highways/PlateauSeparation/Shadow.lean`) and so
   constant along every curve of T_u (`AdmissibleChange.constant_on_connected`,
   `TurmiteLean/Parity/AdmissibleChange.lean` line 146); δ is 0 on every half-edge of a cell outside V_u (the field
   `unvisited_zero`, line 69 of the same file). Hence every cell with a side on C★ lies in V_u, and the premise "a
   cell incident to C★ is unvisited at t(u)" holds at no pair with the common hypotheses: a conditional statement
   with that premise is true and says nothing. State its standing exactly: a deduction from three kernel-checked
   declarations, which the session also checked as Lean examples (item C8: its examples K1 and K2); no theorem of
   the library states it.
   (c) WHAT REMAINS. The commission:
   "The conditional obstructions involving an unvisited cell on D★ or D★ meeting the mirror line still apply at v = r + 3."
   State the list as it now stands, for a pair with the hypotheses of F2: IF a cell with a side on D★ lies outside
   V_u, or IF D★ meets the mirror line, THEN h_u(qN) = 0, and then, by F2 (now kernel-checked), no cell of C★ is
   visited by the lap r. Say for each of the two conditions what it rests on, citing by `path:line` the declarations
   the audit's line 85 cites for it (`history_unvisited` at `TurmiteLean/Parity/History.lean`, `blank_axis_zero` at
   `TurmiteLean/Parity/AxisZero.lean`; display the lines now) and saying plainly which link is a PAPER step of the
   audit and not a declaration: that the labels of the north side of c and of qN agree (the audit's use of
   cross-consistency), that a label is constant along D★, and that D★ is off the origin curve at u. The one instance
   that the session checked as a Lean example is the north neighbour itself (item C8, example K6: qN is a half-edge
   of that cell, so no step along D★ is needed).
   (d) THE TWO NEIGHBOURS. The commission:
   "The north and east neighbours are instances of the D★ condition because north is paired with east at c."
   "Both neighbours being unvisited together would make c a corner of the common visited set, contrary to its interval departure and corner_avoidance_of_blankReturnDataEq."
   Say where the pairing comes from (the audit's line 84 cites a step of the private proof in `SouthSide.lean`: quote
   the audit's tagged words, and say that it is a step inside a private proof, not a public statement); then the
   corner argument with its declarations cited by `path:line` (`IsCornerCell`,
   `TurmiteLean/Parity/CornerCells.lean`; `corner_avoidance_of_blankReturnDataEq`,
   `TurmiteLean/Parity/CornerAvoidance.lean`): c lies in V_u by (b); if both neighbours lay outside V_u, c would be
   a corner cell of V_u, and the theorem keeps the walk off such a cell at every time from t(u) to t(v) − 1, while c
   is a cell of the footprint of exactly those times. Its standing: checked by the session as a Lean example (item
   C8, examples K3 and K4); no theorem of the library states it.
   (e) TWO KINDS OF "VISITED". The commission:
   "Distinguish visitedness by t(u) from a visit on lap r."
   Two or three sentences: membership in V_u is a statement about the walk up to the time t(u); the visit of F2 is
   a positive `visitCount` in the stage field at r = u + ρ, a statement about one later lap; (b) is of the first
   kind and says nothing of the second.
   (f) NECESSARY, NOT SHOWN SUFFICIENT. The commission:
   "State that the remaining conditions for odd north-edge history are necessary and that their sufficiency has not been established."
   State exactly that, once, in your own words, with the conditions named: every cell with a side on D★ in V_u (the
   north and east neighbours among them) and D★ not meeting the mirror line.
   `### 6.2 Transport of a connection between two tilings` (the commission:
   "Transport (§5(5), line 105)."). The superseded wording as a TAGGED quotation:
   the sentence of the audit's line 105 from `Transport to Tᵤ needs` to `no source read restores it.` Say that it is
   SUPERSEDED by the following, each commission sentence QUOTED and answered from the cited declaration:
   "For connected_iff_of_agree the premise is tile agreement on every cell of the base component at the comparison time."
   (quote the statement of `connected_iff_of_agree`, `TurmiteLean/Parity/ContactPersistence.lean`, in a code block
   by script: its hypothesis and its conclusion; item C8, example K5);
   "Absence of intervening exchanges is sufficient to prove this agreement."
   "A later switch can restore a tile."
   "The cited theorem provides no converse requiring exchange-free history."
   "This correction makes no claim that restoration occurs at an admissible pair."
   Say in your own words what changes in the audit's argument and what does not: "needs ... that is, no cell of C★
   exchanged" stated a sufficient condition as if it were required; the audit's conclusion at that place (which lap
   passes the attachment site) is not re-derived here and nothing new is claimed about it.
   `### 6.3 Scope`. The commission:
   "F2 gives a criterion at hypothetical shortest-gap pairs. Forcing odd north-edge history at every such pair (P3), proving Visit at all strict gaps (P), and establishing whether such a pair exists remain separate questions."
   "Leave the general column-count formalisation, base-anchor audit and terminal reachability for later."
   Add what the two theorems do NOT say: which value h_u(qN) takes at any pair; whether the visit holds or fails at
   any pair; anything at a gap other than v = u + ρ + 3 for F2; no column count beyond length one; no base anchor;
   nothing for the terminal question; no statement that a pair satisfying the hypotheses exists.
7. `## 7. Verification` — five short subsections:
   `### 7.1 Builds` (the commission: "Build each new module explicitly and run the repository build serially on the M2." — your explicit
   builds and compiles of the two modules in Phases 1 and 1b, the repository build of record of Phase 3: commands,
   times, exit statuses, job counts from your logs; that the repository's default build target does not include the
   new modules, which is why they are built explicitly — only what your logs show; warnings: none or which; and
   what items F3 and F4 of the figures say about which Lake jobs in the runs of record compiled and which
   replayed);
   `### 7.2 The statements against the contracts` (items B1, C1 to C8: fixed before the brief; the contracts in the
   commission's notation closed in an independently written Lean file; the printed types equal; the captured
   signatures against the fixed targets and pinned byte for byte by the driver's W11; and your own conformance
   results, by your logs; "Capture the elaborated public signatures.");
   `### 7.3 The focused driver` (the commission:
   "Inventory every new proof-module constant, including private and generated declarations, by exact kernel identity, kind and defining module."
   "Compare with an independent inventory of the compiled environment."
   — what the five files are, one or two lines each, and that the four program files were made from the four of
   `scripts/plateau_all_gap_sharing/` by replacements; the run of record: start, end, exit, last line; the
   inventory: the total and its parts by kind of name and by module, with a table of all declarations — index, kind,
   defining module, name, dependencies — made by script from the run of record's files, and where the kernel
   identities are; that every dependency is one of propext, Classical.choice and Quot.sound;
   "Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts."
   — the source scan and what it excludes; the controls: how many, and that each behaved as required or was a
   "report" item, from your results file; items E1 to E4, with the limits of E2 stated as what they are);
   `### 7.4 The exporter and nanoda check` (the commission:
   "Export the entire dependency closure from an isolated snapshot of the final sources, match it to the compiled declarations, and run pinned nanoda with only propext, Classical.choice and Quot.sound permitted."
   "Include valid, ill-typed and forbidden-axiom fixtures and a rejected proof-body mutation for each public target."
   "Record commands, statuses, hashes and a manifest with the focused evidence."
   — items D1 to D8, and D9 (the session's comparison of compiled files, which is apart from the chain), in your own
   words but with the figures as given; say exactly what kind of independence it has
   and has not; which inventory was obtained independently of which; that the chain ran TWICE and why, and which
   run is the run of record);
   `### 7.5 The seven inherited drivers` (the commission's paragraph, its line 44, QUOTED by script, and its mapping
   as a code block copied by script from the verbatim record (the commission's lines 46 to 52); the seven runs, each
   once: start, end, exit, last line, line count; the fourteen and six times five outputs — 44 files — identical to
   their blobs at 0145710d under `docs/m2_all_gap_visit_criterion_next_lap_sharing_evidence/` at its root,
   `focused_f2_f3/`, `focused_top_right_cell/`, `focused_lower_row_separation/`, `focused_south_support_side/`,
   `focused_first_contact_visit_count/` and `focused/`, by your comparison and by the session's, items F1 and F2;
   the disposable checkout: what it is, who made it and how, what it holds and what it does not, item F6, and that
   its build directory was copied, not built afresh — say what that means for what run 1 shows; what else run 1
   wrote there, item F4; how the runs were started and their times, item F5; that the comparisons were made before
   any copy was staged, and that copies are placed in the evidence folder with their digests; the new theorems' own
   evidence is `focused/` (the new driver's run of record) and `nanoda/` (the session's export-and-check), named
   apart from the seven inherited runs).
8. `## 8. Preservation` — the three baseline lists and that every check found them unchanged (item G, and your own
   `shasum -c` runs): the commission's totals, QUOTED
   ("Add the new proof sources, verbatim commission, one report and focused verification material in one additions-only local commit."
   "Preserve all 11,732 inherited paths, including 834 Lean sources, frozen M6, 1,321 docs/m6_* paths and 10,980 files in 116 prior archives."
   "Add nothing inside an inherited archive."); the author's untracked
   files, count and digest only
   ("Recheck the private baseline by the established content-list method and report only count and SHA-256, expected 1,514 and e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c."). What is
   new: the record, the two modules, the five driver files, the evidence folder, this report. The comparison of the
   COMMIT's tree with its parent by path, mode and blob ("Verify the sole parent and compare full trees by path, mode and blob.")
   can only be made after the commit: say that it is the session's check after the commit, reported to the author,
   and that this report cannot contain it; the last recheck of the private baseline before the placement is recorded
   in the evidence folder (`orchestrator_checks/`), not here.
9. `## 9. Limits, failures and unverified claims` — by party and exhaustively from the logs: (a) the commission's
   obligations: go through its opening, its sections 1 to 3 and its last paragraph and say for each obligation
   whether it is met, and by what; where one is met in another form than the commission's words, say so (a focused
   driver directory under `scripts/` counted among the "focused verification material"; the disposable checkout as a
   local clone with the new files copied in and a copied build directory; the conjunction, qS, qN and the visit
   proposition without definitions; two private helpers of an accepted module proved again in `ColumnHistory.lean`;
   the nanoda chain run twice, item D1; the two corrections carried as report text with citations, some deductions
   also as Lean examples of the session and none as a theorem of the library); the open questions in the
   commission's words; (b) what the driver does not establish (your own list, and the limits of item E2); (c) the
   nanoda check's standing (the heading of item D); (d) your own breaches and failures of ALL phases with counts
   from your logs (item H gives the session's counts: compare, and report a difference instead of adjusting), and
   the session's own list by reference to `process/my_failures.txt` with its item count — and say in one sentence
   that a clause of the first brief put an overstated sentence into both module headers, which Phase 1b removed
   before any commit (that list's item 4); (e) what nobody verified: the proofs of inherited theorems were not
   re-read (they are kernel-checked through the build and re-checked by nanoda as dependencies); the independent
   review's own text beyond what the commission says of it (by party, as in section 2); the paper audit's
   deductions beyond the two statements and beyond the steps that section 6 cites; the PAPER links of section 6.1
   (c) and (d); executable behaviour; (f) no stage evaluation
   ("No stage evaluation anywhere, including scratch, #eval or #reduce."):
   say what was checked for that and by whom — only what a log shows.
10. `## 10. Evidence map` — the paths a reader needs, in a short list: the record, the two modules, the driver, the
   evidence folder's parts (section 3 below), and the commands that re-run the checks (the usage lines of the
   verifier and of the seven focused drivers), each into a NEW destination.

Rules for the text (each sentence is checked against a log or a source line before it is written):
- A number, a time or a digest goes into the text only from an output you saw (yours) or from
  `P4/session_figures.txt` (the session's). Every time carries its date. Who did what is said by party ("the
  subagent", "the orchestrating session"); no blanket sentence about conduct ("no rule was broken", "everything was
  verified").
- "Kernel-checked by the pinned Lean" only of what `lake` or `lean` compiled without error in your own runs: the two
  public theorems, their private helpers and the generated auxiliaries. "Checked by nanoda" only by the session's
  figures. Of the session's examples K1 to K6 say "checked as Lean examples by the session" and never "proved in
  the library" or "a theorem".
- Never a sentence saying or implying that an admissible pair exists, that a pair reachable from blank was exhibited
  or excluded, that a visit holds or fails at an actual pair, that h_u(qN) or h_u(qS) has a stated value at an
  actual pair, that qS lies or does not lie on an origin curve at an actual pair, that a tile is restored at an
  actual pair, or that anything follows for a base anchor or for the terminal question; never say that a result is
  "nearer" or that the strict-gap question is "almost" settled. Never turn "necessary" into "sufficient", and never
  write "cannot be derived" where the sources support only "is not established here".
- Never call the nanoda check "independent" without saying of what; never present it as a third party's.
- Statements are quoted verbatim (by script) or described as "in words"; a paraphrase is never set as a statement.
  A quotation outside a code block and outside a block quotation is TAGGED: `«text»[C:<n>]` or `«text»[C:<n>-<m>]`
  for the commission, where the numbers are lines of the verbatim record
  `docs/m2_north_edge_history_shortest_gap_instruction_verbatim.md` (67 lines; the commission is its lines 12 to
  67, so line n of the commission is line n + 11 of the record), and `«text»[M2:<repository path>:<n>]` or
  `«text»[M2:<path>:<n>-<m>]` for a file of the repository (a document, a Lean file, a script). The text between the
  guillemets, white space collapsed, must occur in the named line or lines (joined by single spaces). I check every
  tag with a script of my own that shares no code with yours. Check them yourself with a quotation-check script over
  the whole text and keep its output as `A/final/quote_check_main_text_v1_out.txt`. Every citation of a declaration
  by `path:line` (a name followed by its file and line) is checked by a further script of yours (the cited line
  holds the cited name); keep its output as `A/final/cite_check_main_text_v1_out.txt`.
- No commit hash of this milestone, no "pushed", no "tagged", no future tense about what the author will do. No
  path outside the repository, no agent id, no e-mail address, no file counts of the evidence folder (the README
  and the manifest carry those).
- In prose use c (the prescribed cell), qS, qN, z, s and r = u + ρ as the commission does; where a quoted line of
  the audit or of a Lean file uses another name (c★, q★, a, b), say so once.
- Reading: beyond the earlier briefs' permissions you may read, in this phase,
  `docs/m2_strict_gap_visit_forcing_audit.md` in full; the declarations that section 6 cites, each in its named
  file and ONLY around the cited lines: `TurmiteLean/Parity/AdmissibleChange.lean` lines 55 to 75 and 140 to 160,
  `TurmiteLean/Highways/PlateauSeparation/Shadow.lean` lines 45 to 65, `TurmiteLean/Parity/CornerCells.lean` lines
  20 to 35, `TurmiteLean/Parity/CornerAvoidance.lean` lines 115 to 135, `TurmiteLean/Parity/ContactPersistence.lean`
  lines 36 to 52, `TurmiteLean/Parity/History.lean` lines 155 to 166, `TurmiteLean/Parity/AxisZero.lean` lines 120
  to 127; sections 7 to 10 of `docs/m2_all_gap_visit_criterion_next_lap_sharing_report.md` as the model for
  sections 7 to 10 here (find their line range with `grep -n '^## '` on that one file); `REC` and the fourteen
  outputs in `CK`. Nothing else under `docs/` beyond the earlier lists. The six Replay modules stay closed; no
  wildcard or directory in a content command under `TurmiteLean/`.

## 3. Task B — your staging tree (in scratch; nothing placed)
Prepare the files of YOUR work for the evidence folder, as a tree `A/stage_1/place/` holding them at their
repository-relative paths, and a map `A/stage_map_1.tsv` (one line per file: repository-relative path, TAB, the
absolute scratch source; byte copies, mode 644). `EV` = `docs/m2_north_edge_history_shortest_gap_evidence`.
Destinations:
- `EV/` itself — the FOURTEEN outputs of run 1 under their names, byte copies from
  `CK/docs/m2_north_edge_history_parity_outputs/` (the commission has the comparison come
  "before copying the results into the new milestone evidence"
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
- `EV/focused_first_contact_visit_count/` and `EV/focused_first_contact_visit_count_run/` — likewise from
  `REC/focused_first_contact_visit_count/` and `A/record_fcv_*`;
- `EV/focused_all_gap_sharing/` and `EV/focused_all_gap_sharing_run/` — likewise from
  `REC/focused_all_gap_sharing/` and `A/record_ags_*`;
- `EV/focused/` — the five files of `REC/focused_north_edge_history/`, under their names (the new theorems' checks,
  recorded separately); `EV/focused_run/` — `start.txt`, `end.txt` and `focused_run_output.txt` (the byte copy of
  `A/record_neh_run.txt`);
- `EV/repository_build_run/` — `start.txt`, `end.txt` and `build_output.txt` (the byte copy of
  `A/record_build_run.txt`);
- `EV/subagent/phase1/inventory_out.txt` and `EV/subagent/phase1/inventory_out_2.txt` — the two outputs of your
  inventory (`A/inventory_out.txt`, of Phase 1, and `A/inventory_out_2.txt`, on the final sources), under exactly
  these paths: the session's nanoda README cites both;
- everything else under `EV/subagent/`, in subfolders of your choice (`logs/`, `phase1/`, `driver_development/`,
  `controls/`, `runs_of_record/`, `phase4/` or similar): your logs (clock, steps, conduct, failures); the preflight,
  status and baseline-check outputs of every phase; the build and compile logs of Phases 1 and 1b; your conformance
  files and their outputs (the failed first run too); your inventory files and their outputs; your scans and helper
  scripts; your drafts of the two modules as first placed and the record of the Phase 1 and Phase 1b documentation
  edits; `make_driver.py`, the replacement table and the diffs against the model; the development runs' outputs
  and ONE digest listing of each development destination in place of its files (the run of record holds the same
  bytes); the controls: the generator script, the commands and results files and ONE digest listing of the control
  inputs in place of the tampered copies themselves; the Phase 3 tables, listings, comparison outputs and scripts.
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
   digests; a listing of `CK/docs/m2_north_edge_history_parity_outputs` (the fourteen files) and of the seven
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
place where a proved statement or the proof departs from the commission's words; any sentence of section 6 that
the brief asks for and that you find stronger than its sources (do not write it: report it); every figure of mine
that you could not reconcile with your own logs (do not adjust: report); the staging tree (files, bytes, the
folders, what was left out); the state check; every failure, breach and harness display with its clock reading,
with your three counts (messages with more than one tool call; commands with a relative repository path; commands
with a second `cd`); whether your context was compacted; what you did NOT do.
