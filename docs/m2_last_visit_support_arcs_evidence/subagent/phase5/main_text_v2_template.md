# M2: last visit to the top-right cell and exclusion of two support arcs

Branch `lean/m2-last-visit-two-support-arcs-2026-12-12`; baseline `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471`, sole
parent `757cc56e45ef3dccad6243ed64e2ae40917d91c4`. Times are GMT, each with its date. The session is the orchestrating
Claude Fable 5.2 session; the subagent is the Claude Opus 5.5 subagent that wrote the two modules, the focused driver
and the first two versions of this text. Quotations stand between guillemets, marked C with a line of the verbatim record
`docs/m2_last_visit_support_arcs_instruction_verbatim.md`, in which the commission is lines 14 to 106, or M2 with a
repository path and line, the lines of a span joined by single spaces. A declaration is cited with `path:line`, the line
holding its name. Items A1 to H are the session's figures, composed by script on 2026-12-13 at 02:10:13 GMT; the primed
items D1' and H' are of their addendum, composed on 2026-12-13 at 03:13:49 GMT.

## 1. Status

Four public theorems are kernel-checked by the pinned Lean, version 4.34.1:
`topRight_cell_north_history_eq_natParity_last_pass` (the commission's A), `topRight_cell_last_pass_exchanged` (its B)
and `topRight_cell_side_history_eq_natParity_last_pass` (its C) in the module
`TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit`, and `not_both_entry_sides_support_of_gap_three` (its D)
in `TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs`. In the source, the proof of C applies B (line 245
of `LastVisit.lean`), and the proof of A takes its witness from the visited set at u through two private helpers (line
283), then applies C at the south side and the second conjunct of the accepted F1 (lines 285 to 289). All four are
conditional on their hypotheses: none says that a pair of returns with those hypotheses exists, none says which parity
the last visiting lap k has at any pair, and D does not say that a cell with exactly one supporting entry side exists
at any pair. The two further propositions of the commission's section 3, the criterion with `k % 2 = 0` and the mask
equivalence `returnMask u v x ↔ ∃ s, labelDifference u v ⟨x, s⟩ = 1`, are checked as Lean examples in two conformance
files, the session's and the subagent's, and are not declarations of the library. The four statements are proved as
they were fixed before the first brief; the subagent found no difference between a proved statement and the
commission's words, and no obligation that this text can meet is left open (section 9). Section 6 supersedes three
wordings of the paper audit, as the commission asks; that supersession is text with citations, not a theorem. What
stays open is P3: {{QC:68|At each shortest-gap tuple the remaining P3 question is whether admissibility forces k even.}}
{{QC:68|Neither the parity formula nor the support exclusion alone settles P3.}} The work is one local commit on the
new branch, made in an isolated linked worktree of the repository at the accepted commit.

## 2. Starting point

The baseline is commit `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471`; its sole parent is
`757cc56e45ef3dccad6243ed64e2ae40917d91c4`, whose sole parent is `0145710df90a1a7da935e727d1d2a663ade05bcd`, and at the
start no remote branch contained either of the first two (item A2, the session's read-only git queries of 2026-12-12
at 23:51:05 GMT). The blob `lean-toolchain` at `a3d09ee7`
reads `leanprover/lean4:v4.34.1` (item A2), and `lake env lean --version` printed version 4.34.1 for the subagent in
the worktree (2026-12-13 00:04:45 GMT). At the start the session found the original checkout at HEAD `a3d09ee7` with
nothing staged, no tracked file modified and 12,380 paths, 838 Lean files and 1,321 under `docs/m6_*` (item A3), and
its private baseline verified, 1,514 files with the listed content (item A4). The commission:
{{QC:5|Use a fresh local proof branch at the exact accepted commit in an isolated linked worktree for this commission.}}
The session made the branch `lean/m2-last-visit-two-support-arcs-2026-12-12` and the linked worktree with one command,
`git worktree add -b`, on 2026-12-12 at 23:51:36 GMT; it wrote the new branch ref with its reflog and the worktree's
registration into the repository's shared git directory, and nothing else there or in the original checkout's working
files, index or branch selection (item A5). The worktree started without build products; the session built the
baseline in it on 2026-12-12, `lake build` from 23:52:05 to 23:53:12 GMT (exit 0, 35 jobs) and the build of
`TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion` from 23:53:22 to 23:55:34 GMT (exit 0, 197 jobs; item
A5).

The commission's first paragraph reports a review:
{{QC:3|The independent review accepts the main paper deductions~~with three wording corrections below.}} The subagent
has not seen that review. Of the session, item A1 states that on 2026-12-12 at 21:31:11 GMT the author pasted into the
session's chat a review of commit `a3d09ee7` whose opening sentence accepts that commit as a paper-audit milestone
subject to three wording corrections, which the session treated as a review and not as a commission, and that on
2026-12-12 at 23:41:24 GMT the author answered the session's question about those corrections with the two words
`Carry forward`. For what the review holds, this text relies on the commission's own words.

The paper source of target A is `docs/m2_p3_north_edge_history_forcing_audit.md`: its section 6 states the lemma at
lines 124 to 137, and its section 3 derives it in item (4) and two consequences in item (5). By its own standing it is
a paper audit:
{{QM:docs/m2_p3_north_edge_history_forcing_audit.md:9|This is a paper audit by source reading and symbolic reasoning.}}
The commission: {{QC:9|Treat its new deductions and the review argument in §2 below as proof proposals to check.}}

The commission is recorded verbatim in `docs/m2_last_visit_support_arcs_instruction_verbatim.md` (106 lines, 21,402
bytes, sha256 `040a08db169dc1bedd279c9c85a69e77f383b7fef61654d1dcb02529f3d0a015`): lines 1 to 12 are the session's
header, lines 14 to 106 the commission's 93 lines. The seven new source files, as frozen before the runs of record (item
F3) and checked by the subagent before run 1 (2026-12-13 01:31:09 GMT):

{{TABLE:snapshot}}

No existing file of the repository is changed: the worktree's status lists only the new entries, `git diff --stat` is
empty, and each of the 12,380 tracked files keeps its baseline digest (section 8).

## 3. The four theorems and their contracts

A, B and C stand in `TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean`, import path
`TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit`; D in
`TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean`, import path
`TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs`. Each module has one import line, of an accepted module
(`TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory` and `TurmiteLean.Highways.PlateauFirstContact.Bounds`), so
neither imports the other, and the root module `TurmiteLean.lean` imports neither: none of its 29 import lines names
`Highways` or `PlateauLastVisitSupportArcs` (the subagent's count, 2026-12-13 02:19:46 GMT).

| theorem | hypotheses, in order | conclusion, in words |
|---|---|---|
| A, `LastVisit.lean` lines 267 to 280 | `(u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (c : Cell)`, then `hc`, the top-right conjunction with F written out | some k satisfies the three clauses of Last(k), and the history label of qN at u is `natParity (k + 1)` |
| B, lines 196 to 210 | the same eight, then `(k : Nat)` and `hk`, the three clauses of Last(k) as one conjunction | `Exchanged (lapIter k Parity.blank) c` |
| C, lines 229 to 243 | the same ten as B | for every side s, the history label of `⟨c, s⟩` at u is `natParity (k + 1)` |
| D, `SupportArcs.lean` lines 252 to 255 | `(u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (_huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (x : Cell)` | δ = `labelDifference u v` is not 1 at both entry sides of x |

The elaborated statements, verbatim: Lean's own print, with fully qualified names and proof terms, copied by script
from `focused/plateau_last_visit_support_arcs_theorem_statements.txt` of the new driver's run of record.

{{CODEREC}}

The commission's notation: {{QC:9|Write σₘ = lapIter m Parity.blank~~blank_blockAligned.finiteRotorSupport i.}}
{{QC:11|For targets A–C take u v : Nat~~and BlankReturnDataEq u v.}}
{{QC:11|Prescribe c : Cell with exactly the F1 conjunction~~walkFootprint Parity.blank (t u) (t v):}}

{{CODEC:13}}

{{QC:15|Write qS = ⟨c, Side.south⟩, qN = ⟨(c.1, c.2 + 1), Side.south⟩.}}
{{QC:15|Use the following abbreviation only to read this prompt.~~Write its three clauses out in the contracts.}}

{{CODEC:17-18}}

The statements write all of this out: the modules declare theorems only, so no definition is declared for the
conjunction, qS, qN or Last(k). In B and C the three clauses of Last(k) form ONE hypothesis `hk`, a conjunction in the
commission's order (a decision of the session, item B2); in A they are the first three conjuncts under the existential,
exactly as the audit's lines 124 to 137 have them (items B3 and C2). Lines 43 and 53 to 54 of the record, then the
commission's sentences on the contracts, each answered from the statements:

{{CODEC:30}}

{{CODEC:40-41}}

| the commission | answer from the statements |
|---|---|
| {{QC:20|A. Prove topRight_cell_north_history_eq_natParity_last_pass exactly as proposed in the audit, lines 124–137:}} | lines 267 to 280 of `LastVisit.lean` equal the audit's lines 124 to 137 character for character, the last followed by ` := by` (the subagent's comparison by script, 2026-12-13 00:41:00 GMT) |
| {{QC:26|B. For every prescribed k : Nat satisfying Last(k), prove Exchanged σₖ c.}} | B takes `k` and `hk` and concludes `Exchanged (lapIter k Parity.blank) c` |
| {{QC:28|C. For every prescribed k : Nat satisfying Last(k), prove}} (line 43 of the record) | C concludes it with `historyParity Parity.blank blank_blockAligned u ⟨c, s⟩` for hᵤ(⟨c,s⟩) |
| {{QC:32|A supplies its own witness.}} | A is an existential; its proof builds the witness from the visited set at u |
| {{QC:32|B and C apply to any qualifying k without assuming exchange, the history value or passage through a specified side.}} | `hk` is the only hypothesis on k; neither statement assumes `Exchanged`, a label value or `OnGamma` at a named side |
| {{QC:32|For all three, use F1's full scope without ρ, FirstSinglePass, a gap condition, a slide hypothesis or terminality.}} | A, B and C have exactly the hypotheses of F1, `topRight_cell_even_and_south_history_eq_north_history` (`TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean:206`), with `k` and `hk` added in B and C |
| {{QC:32|Last(k) concerns visits to the cell c.}} {{QC:32|The existing LastContact concerns an entire component.}} | the clauses of `hk` concern the arcs of the cell c on the origin curve, counted on its two entry sides by `visitCount` (`TurmiteLean/Parity/Lap.lean:70`); `LastContact` occurs in no statement |
| {{QC:32|The final lap visiting c can use the south side even if no earlier lap carried qN.}} | `hk` names no side, and C holds for every side |
| {{QC:34|The formula concerns the actual counters at t(u).}} | `historyParity` (`TurmiteLean/Parity/DecisionDomains.lean:269`) is by its definition the parity of the counter of the actual walk at the return time |
| {{QC:38|D. Keep odd u and v, u < v and BlankReturnDataEq u v. Add ρ : Nat, FirstSinglePass u v ρ and v = u + ρ + 3.}} {{QC:38|For every x : Cell prove}} (lines 53 and 54 of the record) | D has these hypotheses, binds `x` last and concludes that negation, δ written as `labelDifference u v` |
| {{QC:43|This is global over the lattice.}} {{QC:43|Omit c and its top-right hypothesis entirely.}} | D names no cell c and assumes nothing of `x` |
| {{QC:43|Allow both slide outcomes, every admissible ρ, either history value, and both possibilities for whether the two arcs lie on the same base curve.}} | no hypothesis on `BlankReturnDataEq (u + 2) (v + 2)` or its negation, none on ρ beyond `FirstSinglePass u v ρ` and the gap, none on a label and none on curve connection |
| {{QC:43|In particular, assuming returnMask u v x would make this target trivial and would lose the case at issue.}} | no hypothesis on `returnMask` |

Two points on D. Its hypothesis `u < v` is named `_huv` because the proof does not use it (it follows from
`v = u + ρ + 3`); the commission prescribes it, it is part of the type as fixed, and keeping the name is a decision of
the session (item B4). And D has no hypothesis on `returnMask`, on a slide, on a history value or on curve connection.

### 3.1 The contract examples

> {{QC:51|Write independent Lean examples importing the public theorems.}} {{QC:51|Check the exact four types.}} {{QC:51|Extract k once from A and apply B and C to that witness.}} {{QC:51|Under the shortest-gap hypotheses combine A with the accepted F2 (GapThreeCriterion.lean:225) to check, for the same c and k,}}

{{CODEC:53-54}}

> {{QC:56|The visit is to z.}} {{QC:56|Also derive from D and admissibility, at arbitrary x, the contract example}}

{{CODEC:58}}

> {{QC:60|Use arc constancy to pass from an arbitrary side to its entry representative.}} {{QC:60|Capture the examples, their results and the fully elaborated public signatures.}}

The session's conformance file (item C1, 238 lines, sha256 `746fbdbf848fad8ed836c9b8a2ed4e8ab52652b3404238073ca7a5e04869af33`)
was written by the session from its own fixed targets (file time 2026-12-13 00:05:58 GMT, before the subagent's first
hand-back, stamped 2026-12-13T00:44:17Z) and not changed afterwards; it imports the two new modules and
`TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion`. The session compiled it with the pinned Lean on the
bytes of the subagent's first hand-back (2026-12-13 00:50:18 GMT) and on the final bytes (2026-12-13 01:27:38 GMT): exit
0 each time, empty standard error, no line holding `error` or `warning`, the two outputs identical (79 lines, sha256
`9da991bef22f9f1afa969b54e13b5de0f6c11b01091eb9520e44e82f6ac86db1`). Its examples, by the line each begins at:

| line | what it checks | answers |
|---|---|---|
| 19, 34, 50, 66 | each fixed proposition, cut from the targets file by script, closed by the bare theorem | the exact four types |
| 73 | B and C with the three clauses of Last(k) as three separate hypotheses | — |
| 85 | from C twice: any two sides of c carry the same label at u | — |
| 96 | from C: two last-visit indices k and k' have `natParity (k + 1) = natParity (k' + 1)` | — |
| 109 | ONE k taken from A, B and C applied to it, A's value kept, and with F2 the visit holds exactly when `k % 2 = 0` | k once; the criterion; the visit to z |
| 147 | the same equivalence for every last-visit index k, through C at the south side, the second conjunct of F1 and F2 | the criterion |
| 170 | the mask equivalence, from D, `labelDifference_admissible`, its field `arc_constant`, `arcEntry_mem`, `arcEntry_entry` and `entry_iff_pair` | the mask example; arc constancy |
| 203 | D as an implication between the two entry sides | — |
| 215, 221 | D at ρ = 0; D with a slide hypothesis or its negation present and unused | — |
| 229 to 236 | `#check @` and `#print axioms` of the four theorems, each `[propext, Classical.choice, Quot.sound]` | the signatures |

The subagent's conformance file (`subagent/phase1/conform_2.lean.txt`, 383 lines, 23 examples) was generated by its
script from the session's targets file. It holds the exact four types, each fixed proposition copied by the script and
closed by `@name`; the two contract propositions, the first with one k taken from A and B, C and F2 applied at the same
u, v, ρ and c; the four types again in the commission's notation; one witness with B and C at the four literal sides;
the criterion for every k with Last(k); two examples reading A's equation as the parity of the counter at t(u); and
eight scope examples (B and C with an unused ρ, `FirstSinglePass` and three gap relations, and at k + 1 = u; D with a
slide hypothesis or its negation unused, at ρ = 0, and every cell either in the mask or carrying 0 at both entry
sides). It prints the four signatures, plainly and with proof terms, and their axioms, each `[propext, Classical.choice,
Quot.sound]`. Its run of 2026-12-13 00:35:17 to 00:35:19 GMT exited 0 with no error or warning line; the reruns after
the refactor (00:38:20 GMT) and after the documentation correction (00:54:29 GMT) printed the same bytes. A first file
failed at 00:34:53 GMT with six errors asking for `noncomputable` on six scratch abbreviations; it is kept.

Every item of this subsection is an `example`, or a print command, in a file outside the library, elaborated by the
pinned Lean against the compiled modules; none is a declaration of the repository, and the four public theorems named
at the head of this section are the only public declarations this milestone adds.

The derived examples use these inherited declarations, as displayed by the subagent on 2026-12-13: for the criterion
F2, `topRight_cell_visit_iff_north_history_odd_of_gap_three`
(`TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean:225`), and for every k the second conjunct of F1;
for the mask `labelDifference_admissible` (`TurmiteLean/Highways/PlateauSeparation/Shadow.lean:59`), an
`AdmissibleChange` (`TurmiteLean/Parity/AdmissibleChange.lean:63`) with the field `arc_constant`
(`TurmiteLean/Parity/AdmissibleChange.lean:67`); from an arbitrary side to its entry representative `arcEntry`
(`TurmiteLean/Parity/Symbols.lean:87`), the entry side on the same tile arc, with `arcEntry_mem`
(`TurmiteLean/Parity/Symbols.lean:103`), `arcEntry_entry` (`TurmiteLean/Parity/Symbols.lean:100`) and `entry_iff_pair`
(`TurmiteLean/Parity/Symbols.lean:96`). `returnMask` (`TurmiteLean/Highways/PlateauSeparation/Shadow.lean:55`) is
`changeMask` (`TurmiteLean/Parity/AdmissibleChange.lean:78`) of δ.

## 4. Proofs of A, B and C

The commission's route, line 47 of the record, sentence by sentence, against the lines of `LastVisit.lean` and the inherited
declarations used, as displayed by the subagent on 2026-12-13:

| the commission | `LastVisit.lean` | inherited declarations |
|---|---|---|
| {{QC:34|One route proves B and C first.}} | B at 196 to 221, C at 229 to 258, A at 267 to 289; C applies B at 245 | — |
| {{QC:34|Footprint membership, W_visited_iff, W_returnTime_visited and equal visited sets put c in the visited set at u.}} | `footprint_cell_visited_at_u`, 119 to 136 | `mem_walkFootprint` (`TurmiteLean/Parity/NonRepetition.lean:62`) at 125; `W_visited_iff` (`TurmiteLean/Parity/History.lean:84`) at 130; `W_returnTime_visited` (`TurmiteLean/Parity/Returns.lean:203`) at 132; the visited conjunct of `blankReturnDataEq_iff` (`TurmiteLean/Parity/ReturnDataBridge.lean:64`) at 134 |
| {{QC:34|Use visited_gammaCells and exists_greatest_below (Parity/ContactIndex.lean:64,102) with gammaCell_iff to obtain k.}} | `exists_last_visiting_lap`, 139 to 150 | `visited_gammaCells` (`TurmiteLean/Parity/ContactIndex.lean:64`) and `exists_greatest_below` (`TurmiteLean/Parity/ContactIndex.lean:102`) at 145; `gammaCell_iff` (`TurmiteLean/Parity/Companions.lean:43`) at 146 and 149 |
| {{QC:34|Zero visits on k < m < u preserve the symbol from k + 1 to u.}} | `last_interval_zero_visits`, 184 to 187, and `symbol_const_of_zero_visits`, 153 to 161, applied at 216 to 219 | `iter_symbol` (`TurmiteLean/Parity/Transport.lean:132`), `lapIter_add` (`TurmiteLean/Parity/DecisionDomains.lean:32`); `lapIter_succ'` (`TurmiteLean/Parity/Returns.lean:112`) at 218 |
| {{QC:34|F1 (PlateauNorthEdgeHistory/ColumnHistory.lean:206) gives evenness at u.}} | 213 to 214, the first conjunct | `topRight_cell_even_and_south_history_eq_north_history` (`TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean:206`) |
| {{QC:34|A single pass at k must therefore start on an odd symbol, and a double pass exchanges automatically (Parity/Lap.lean:153).}} | `exchanged_of_visit_even_after`, 169 to 181, applied at 221; `parity_eq_one_of_add_one_eq_zero`, 164 to 166 | `visitCount_cases` (`TurmiteLean/Parity/Lap.lean:79`); `parity_add` (`TurmiteLean/Parity/Symbols.lean:45`) and `parity_increment_one` (`TurmiteLean/Parity/Symbols.lean:51`) at 178; `exchanged_single_iff` (`TurmiteLean/Parity/Lap.lean:167`) at 176; `exchanged_of_double` (`TurmiteLean/Parity/Lap.lean:164`) at 181; both read off `exchanged_iff` (`TurmiteLean/Parity/Lap.lean:153`) |
| {{QC:34|Use historyParity_succ_gammaCell (Parity/ContactParity.lean:137) and historyParity_blank_const_off_gamma (PlateauFirstContact/Bounds.lean:69) for all four sides.}} | C, 248 to 258, for an arbitrary side `s` (`intro s` at 248) | `historyParity_succ_gammaCell` (`TurmiteLean/Parity/ContactParity.lean:137`) at 251; `visitCount_zero_iff` (`TurmiteLean/Parity/Lap.lean:183`) at 255; `historyParity_blank_const_off_gamma` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:69`) at 256 |
| {{QC:34|Account for the empty intervening interval k + 1 = u.}} | no case of its own: at k + 1 = u the length `u - (k + 1)` of the helper's statement (186) is 0, and 217 and 256 apply their lemmas at length zero | the same two lemmas |
| {{QC:34|Obtain A using the south instance and F1 at the same c.}} | the witness at 282 to 283, C at `Side.south` at 285 to 286, the second conjunct of F1 at 287 to 288, the two joined at 289 | `topRight_cell_even_and_south_history_eq_north_history` (`TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean:206`) |

The six private helpers, their statements copied by script:

{{CODEF:TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean:119-123}}

From `c ∈ F`, `mem_walkFootprint` gives a time t u + n before t v at which the head is at c. `W_visited_iff` puts c in
the visited set of the actual walk at the time t v, `W_returnTime_visited` makes that the stage visited set at the
return v, and the visited conjunct of `BlankReturnDataEq u v` carries it to u.

{{CODEF:TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean:139-142}}

`visited_gammaCells` at the index u gives a lap below u whose origin curve passes c, and `exists_greatest_below` the
greatest such lap k. `gammaCell_iff` turns this into a positive visit count read in the stage field at k and, for each
m strictly between k and u, into a visit count 0 read at m.

{{CODEF:TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean:153-155}}

`lapIter_add` splits the iteration at i, and `iter_symbol` keeps the symbol of a cell that the laps in between do not
visit.

{{CODEF:TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean:164-164}}

A table over the two values of `Parity`, closed by `decide`.

{{CODEF:TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean:169-170}}

The visit count is 0, 1 or 2 (`visitCount_cases`), and 0 contradicts `hpos`. For a single pass the symbol after the lap
is the symbol before it plus `increment 1`, so an even symbol after it forces an odd one before it, and
`exchanged_single_iff` gives the exchange; a double pass exchanges by `exchanged_of_double`.

{{CODEF:TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean:184-186}}

The laps strictly between k and u are re-indexed as k + 1 + m with m < u − (k + 1), and k + 1 + (u − (k + 1)) = u;
`omega` proves both on the variable indices. The helper exists so that no public body calls `omega`: in the subagent's
first inventory, before it, six generated constants of B and C were public.

Values read: B reads the symbol of c in the stage field at u (even, by F1) and, through `lapIter_succ'` and
`lapSymbols` (`TurmiteLean/Parity/Lap.lean:84`), the symbol and visit count at k; C reads each side's label at the
return k + 1 and carries it to the return u, both the parity of a counter of the actual walk. A uses exactly F1's
hypotheses.

Departures from the route, by the source: the laps between k and u are re-indexed in a private helper; the exchange
is read off `exchanged_single_iff` and `exchanged_of_double`, both proved from `exchanged_iff`, not from
`exchanged_iff` directly; symbol preservation reuses `iter_symbol` with `lapIter_add` (lines 153 to 161), with no
induction of its own; the `if` of `historyParity_succ_gammaCell` is removed with `ite_eq_left_of_eq_true` (line 252);
the four sides are one argument for an arbitrary side; and the empty interval needs no case of its own.

The audit's item (4) derives A on paper, writing k★ for the commission's k:
{{QM:docs/m2_p3_north_edge_history_forcing_audit.md:61|By visited_gammaCells~~with c a cell of Γ_{k★}.}} Its next step,
{{QM:docs/m2_p3_north_edge_history_forcing_audit.md:61|so qS ∈ Γ_{k★} or qN ∈ Γ_{k★} (onGamma_cross)}}, with its label
law (T1) for that half-edge, ends with
{{QM:docs/m2_p3_north_edge_history_forcing_audit.md:61|F1 transfers it: hᵤ(qN) = hᵤ(qS) = natParity (k★ + 1).}} Item
(5): {{QM:docs/m2_p3_north_edge_history_forcing_audit.md:62|The lap k★ exchanges c~~(exchanged_iff, Lap.lean:153–154).}}
{{QM:docs/m2_p3_north_edge_history_forcing_audit.md:62|So every side of c has the label~~at u (Bounds.lean:69).}} The
commission asked for these deductions to be checked as proposals. The check found: B and C formalise item (5) step for
step, and no step of item (5) needed a repair; A is obtained from C and F1, by the commission's route, so the half-edge
argument of item (4), through `onGamma_cross`, the mate law and (T1), is not formalised and is neither confirmed nor
refuted here; the steps that item (4) shares with the proof (c visited at u, the greatest lap below u, no side of c on
the origin curves strictly between) are formalised without change.

## 5. Proof of D

The commission's argument, lines 58 and 60 of the record, sentence by sentence, against the lines of `SupportArcs.lean` and the
inherited declarations used, as displayed by the subagent on 2026-12-13 (`labelDifference_zero_on_gamma` writes i, j
and τ for u, v and ρ):

| the commission | `SupportArcs.lean` | inherited declarations |
|---|---|---|
| {{QC:45|Check this argument.}} | the theorem, 246 to 266 (documentation 246 to 251, statement 252 to 255, proof 256 to 266), with its helpers | — |
| {{QC:45|For any fixed half-edge with δ = 1, labelDifference_zero_on_gamma (Bounds.lean:93) excludes carriage on every lap u through r inclusive.}} | 161 to 167 (and 121 to 125) | `labelDifference_zero_on_gamma` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:93`), `parity_one_ne_zero` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:62`) |
| {{QC:45|The remaining laps before v are r + 1 and r + 2.}} | 131, `v = u + ρ + 1 + 1 + 1` from `hgap` | — |
| {{QC:45|The actual history update forces carriage on exactly one of those two.}} | `onGamma_succ_xor_succ_succ`, 115 to 151 | `historyParity_blank_const_off_gamma` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:69`) at 127; `history_label_succ` (proved again, 102 to 112) at 129 and 130; `gammaParity_of` (`TurmiteLean/Parity/Lap.lean:105`) and `gammaParity_of_not` (`TurmiteLean/Parity/Lap.lean:107`) at 146 and 150 |
| {{QC:45|The private onGamma_succ_xor_succ_succ in PlateauFirstContactVisitCount/ShortestGap.lean:303–338 gives the general argument.}} | proved again at 115 to 151 | `onGamma_succ_xor_succ_succ` (`TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean:303`), lines 303 to 339 |
| {{QC:45|Derive any required helper in the new module using accessible declarations.}} | the nine private helpers, 102 to 244 | the private originals cannot be reached from another module |
| {{QC:45|The public top-right specialisation alone has insufficient scope.}} | not used | `topRight_cell_onGamma_succ_xor_succ_succ` (`TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean:481`), about one side of a prescribed top-right cell |
| {{QC:47|Apply this to both fixed entry sides under the negated conclusion.}} | 256, then `visitCounts_of_both_entry_sides`, 178 to 197 (184 to 187) | — |
| {{QC:47|They depend on the colour of x and count its two arcs in every tiling (Parity/Symbols.lean:84, Parity/Lap.lean:70).}} | `unfold visitCount` at 193 and 196 | `entryPair` (`TurmiteLean/Parity/Symbols.lean:84`), `visitCount` (`TurmiteLean/Parity/Lap.lean:70`) |
| {{QC:47|Each contributes exactly one visit across the interval, including when both contribute on one lap.}} | 168 to 175 for each side; 195 to 197 for both | `gammaIndicator_of` (`TurmiteLean/Parity/Lap.lean:110`), `gammaIndicator_of_not` (`TurmiteLean/Parity/Lap.lean:113`) |
| {{QC:47|Thus σᵥ x = σᵤ x + increment 2, contradicting rotor equality by rotorOf_add_two and switchRotor_ne.}} | `symbol_gap_three_of_counts`, 229 to 244, applied at 260; 263 to 266 | the rotor conjunct of `blankReturnDataEq_iff` (`TurmiteLean/Parity/ReturnDataBridge.lean:64`); `rotorOf_add_two` (`TurmiteLean/Parity/Symbols.lean:54`); `switchRotor_ne` (`TurmiteLean/Parity/Symbols.lean:63`) |
| {{QC:47|Keep the counts in Nat until passing to the symbol increment.}} | the counts are `Nat` up to line 244, where `increment_add_increment` joins the two increments | `increment` (`TurmiteLean/Parity/Symbols.lean:43`) |
| {{QC:47|The earlier not_changeMask_of_both establishes cancellation in the mask and by itself leaves the simultaneous-support case open.}} | not used | — |

The check found no step of the argument that needed a repair.

Two private helpers of the accepted module `TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap` are proved
again with statement and proof unchanged, because they are private there: `history_label_succ`, lines 102 to 112 here,
whose original `history_label_succ` (`TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean:259`) stands
at lines 259 to 269; and `onGamma_succ_xor_succ_succ`, lines 115 to 151 here, whose original stands at lines 303 to 339.
The commission cites the second as 303–338; the helper ends at line 339, and the module's documentation names both
figures. By the session's line-by-line comparison (item C4, 2026-12-13 01:31:31 GMT) and the subagent's comparison by
script in this phase, each is identical line by line to its original, 11 and 37 lines.

The seven further private helpers, their statements copied by script:

{{CODEF:TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean:154-159}}

For each m ≤ ρ, `labelDifference_zero_on_gamma` gives δ = 0 on the origin curve of the lap u + m, so δ q = 1 keeps q
off it. `onGamma_succ_xor_succ_succ` puts q on exactly one of the origin curves of the laps r + 1 and r + 2, so the two
indicators sum to 1 in `Nat`.

{{CODEF:TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean:178-183}}

The profile is applied to both entry sides of x, and `visitCount` is by definition the sum of their indicators: the
counts on the laps u to r are 0, and the counts on the laps r + 1 and r + 2 sum to 2. That sum covers the splits 2 + 0,
1 + 1 and 0 + 2; both entry sides carried on one lap is the split 2 + 0 or 0 + 2, so the clause
{{QC:47|including when both contribute on one lap}} needs no case of its own.

{{CODEF:TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean:200-202}}

`lapIter_succ'` and the definition of `lapSymbols` at the variable index m.

{{CODEF:TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean:206-208}}

The lemma of `LastVisit.lean` proved again, since each module is a separate import root.

{{CODEF:TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean:217-217}}

A table over `Symbol`, closed by `decide`.

{{CODEF:TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean:222-222}}

Arithmetic modulo 4 on two natural numbers, closed by `omega`.

{{CODEF:TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean:229-233}}

The laps u to r keep the symbol of x, the laps r + 1 and r + 2 add the increments of their counts, and the symbol table
and `increment_add_increment` join the two increments into the increment of the sum, which `hsum` makes 2 at line 244.

Checked in the source on 2026-12-13: `returnMask` and `not_changeMask_of_both` occur in `SupportArcs.lean` only in its
documentation (lines 30, 31 and 62), and `_huv` only at the binder (line 252) and in the documentation (line 34); the
proof, lines 256 to 266, uses none of them.

## 6. Three wordings of the paper audit superseded, and what stays open

The audit is `docs/m2_p3_north_edge_history_forcing_audit.md` at the baseline: the file equals its blob at `a3d09ee7`
(`git hash-object` and `git rev-parse` of the blob both give `bb04123212727a5d1958cc41dcb0bb6547a3519e`, the subagent's
check of 2026-12-13 02:19:46 GMT), and so does its instruction record
`docs/m2_p3_north_edge_history_forcing_instruction_verbatim.md` (both `46b36b867d9dd078f863365609e577d5784732a3`).
Neither file is changed by this milestone. Where the audit and this section differ, this section holds.

> {{QC:62|Supersede the following three wordings in the new report, leaving the audit and its instruction record byte-for-byte intact.}} {{QC:62|Cite the relevant sources.}}

The notation of this section is the audit's: A is its set of the laps before u that carry qN, r = u + ρ, and y is a
first-contact witness.

### 6.1 Line 68: when an earlier carrying lap exists

(a) Superseded:
{{QM:docs/m2_p3_north_edge_history_forcing_audit.md:68|Under P3, A has an odd number of elements~~which nothing read decides.}}

(b) The commission's wording: {{QC:64|Under odd north-edge history, the set A of earlier laps carrying qN is nonempty.}}
{{QC:64|A carrying lap strictly before max A exists exactly when |A| ≥ 3, since |A| is odd.}}
{{QC:64|When |A| = 1, its sole element already supplies a carrying lap before u.}}

(c) Why. The label is the parity of a counter of the actual walk, `historyParity`
(`TurmiteLean/Parity/DecisionDomains.lean:269`), 0 at the start, `historyParity_zero_at_start`
(`TurmiteLean/Parity/AxisZero.lean:67`); each lap adds the origin-curve indicator `gammaParity`
(`TurmiteLean/Parity/Lap.lean:63`), by `stageCertificate_succ_τ` (`TurmiteLean/Parity/ContactParity.lean:126`) with
`stageCertificate_eq_history` (`TurmiteLean/Parity/History.lean:109`), the update that the private `history_label_succ`
(`TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean:259`) states. Summed over the laps before u, on
paper, the label of qN at u is the parity of |A|. An odd label gives |A| odd, hence nonempty; a carrying lap before max
A then exists exactly when |A| ≥ 3; and when |A| = 1 its one element is a carrying lap before u. The old sentence left
open what an earlier lap is earlier than: read as earlier than u, its equivalence fails at |A| = 1; read as earlier
than max A, it is the commission's second sentence.

(d) Not changed: the case (Z2) at the audit's line 67, whose earlier, even carrying lap is earlier than max A; and its
results (T0) to (T3) and items (4) to (6) of its section 3, which precede the superseded sentence and do not refer to
it.

### 6.2 Line 86: no derivation found is not independence

(a) Superseded: {{QM:docs/m2_p3_north_edge_history_forcing_audit.md:86|No conjunct forces them:}}

(b) The commission's wording:
{{QC:65|“No derivation from the conjuncts examined here forces the parity of the column count.”}}
{{QC:65|The audit leaves logical independence unproved.}}

(c) Why. The audit examined named conjuncts (the cells outside F and so outside M, the rotor conjunct, and the record
at the cells in ObsPi) and one constraint modulo four, and found no derivation of the column parities among them: a
statement about what was examined. The words {{QM:docs/m2_p3_north_edge_history_forcing_audit.md:86|No conjunct forces them}}
read as a statement that no derivation exists, which the audit does not prove. Whether the conjuncts force those
parities or leave them free is not established, there or here; this milestone proves nothing about the column count.
This report reads the audit's words just before,
{{QM:docs/m2_p3_north_edge_history_forcing_audit.md:86|The term that stays free is those parities.}}, in the same
sense, as not determined by what was examined, which the commission's second sentence on that line covers; that
reading is this report's, not the commission's wording.

(d) Not changed: the audit's reading of each conjunct on that line; its finding that the modulo-four identity selects
no branch; and its last sentence,
{{QM:docs/m2_p3_north_edge_history_forcing_audit.md:86|No further constraint forcing the count was found.}}, which
already speaks of what was found.

### 6.3 Line 102: first carried is relative to u

(a) Superseded: {{QM:docs/m2_p3_north_edge_history_forcing_audit.md:102|Both sides of that arc are first carried by the lap r + 1}}

(b) The commission's wording:
{{QC:66|The two sides of the support arc of a first-contact witness y are first carried on or after u by lap r + 1.}}
{{QC:66|Their label 1 at u already entails earlier carriage before u.}}

(c) Why. `labelDifference_zero_on_gamma` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:93`) gives δ = 0 on
the origin curves of the laps u to r, so a half-edge with δ = 1 is not carried on those laps; the audit's derivation on
that line places the first carriage on or after u at the lap r + 1. Before u it is otherwise: if no lap before u
carried a half-edge, `historyParity_blank_const_off_gamma` at i = 0 and n = u with `historyParity_zero_at_start` would
make its label 0 at u, so label 1 at u entails carriage on some lap before u. The same line of the audit gives that
label: {{QM:docs/m2_p3_north_edge_history_forcing_audit.md:102|At every tuple with (H) the arc of y~~label 1 at u}}.
Read without the words {{QC:66|on or after u}}, the old clause would contradict it.

(d) Not changed: the counts of y on the laps r, r + 1 and r + 2 that the audit derives on that line, and the exchange
at r.

### 6.4 What the results leave open

> {{QC:68|Explain exactly what the results leave open.}} {{QC:68|At each shortest-gap tuple the remaining P3 question is whether admissibility forces k even.}} {{QC:68|Neither the parity formula nor the support exclusion alone settles P3.}} {{QC:68|Leave the full visit-count classification, longer-gap forcing, general column-count formalisation, base-anchor and terminal reachability audits for later.}} {{QC:68|Make no existence claim about admissible pairs.}}

A gives, at every pair with F1's hypotheses, a last lap k < u visiting c, with the label of qN at u equal to
`natParity (k + 1)`; C gives that label at every side of c for every such k. With F2, kernel-checked at the baseline,
at a shortest-gap tuple (ρ with `FirstSinglePass u v ρ` and `v = u + ρ + 3`) the visit of F2 holds if and only if k is
even: a Lean example of the two conformance files, not a theorem of the library. P3, odd north-edge history at every shortest-gap tuple, is therefore the statement that k is even at every
such tuple, as the audit already reads it:
{{QM:docs/m2_p3_north_edge_history_forcing_audit.md:139|It asserts the last visiting lap~~this k is even.}} Nothing
here proves or refutes it. D excludes a cell with both entry sides supporting; with admissibility
(`labelDifference_admissible`) it makes the mask equivalence of line 71 of the record hold, as an example; D says nothing
about the parity of k.

Not claimed here: which parity k has at any pair; whether the visit holds or fails at any pair; anything at a gap other
than v = u + ρ + 3 for D or for the criterion example; a visit-count classification; a column count; a base anchor;
anything on the terminal question; that a pair satisfying the hypotheses exists.

## 7. Verification

### 7.1 Builds

> {{QC:72|Build each new module explicitly and run the repository build serially on the M2.}}

The subagent's builds and compiles, each alone, from its clock and build logs (2026-12-13 GMT):

| phase | command | start–end | result |
|---|---|---|---|
| 1 | `lake build TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit` | 00:23:12–00:23:13 | exit 0; `Build completed successfully (191 jobs).`; 1 `Built`, 11 `Replayed` |
| 1 | `lake env lean` on `LastVisit.lean` | 00:23:13–00:23:14 | exit 0 |
| 1 | `lake build TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs` | 00:27:52–00:27:53 | exit 0; 181 jobs; 1 `Built`, 9 `Replayed` |
| 1 | `lake env lean` on `SupportArcs.lean` | 00:27:53–00:27:54 | exit 0 |
| 1 | the build of `LastVisit`, after documentation edits | 00:28:06–00:28:07 | exit 0; 191 jobs; 1 `Built`, 11 `Replayed` |
| 1 | `lake env lean` on `LastVisit.lean` | 00:28:07–00:28:08 | exit 0 |
| 1 | `lake build` | 00:28:21–00:28:22 | exit 0; `Build completed successfully (35 jobs).` only |
| 1 | the build of `LastVisit`, after the refactor of its index arithmetic | 00:37:51–00:37:52 | exit 0; 191 jobs; 1 `Built`, 11 `Replayed` |
| 1 | `lake env lean` on `LastVisit.lean` | 00:37:52–00:37:53 | exit 0 |
| 1 | `lake build` | 00:39:08 | exit 0; 35 jobs only |
| 2 | the build of `SupportArcs`, after the documentation correction | 00:54:25–00:54:26 | exit 0; 181 jobs; 1 `Built`, 9 `Replayed` |
| 2 | `lake env lean` on `SupportArcs.lean` | by 00:54:28 | exit 0, output identical to the first |
| 3 | the new driver's run of record: `lake build` of both modules, then `lake env lean` on each | 01:49:48–01:50:09 | exit 0; 192 jobs, both modules `Replayed`; the two compiles at output lines 218 and 222 |
| 3 | `lake build`, of record | 01:50:46–01:50:47 | exit 0; `Build completed successfully (35 jobs).` only |

No line of these outputs holds a warning or an error (the subagent's count); in scratch, before placement, one
development compile failed and two printed a warning, both removed (section 9). The repository's build reaches neither
new module, since the root module imports no Highways module, so each was built by name. The machine was shared with
another party's builds during the round (item A6), so durations say nothing about the proofs.

### 7.2 The statements against the contracts

| check | by | result |
|---|---|---|
| the six propositions fixed before the first brief (A to D and the two contract propositions) | the session (item B1) | `targets_fixed.lean`, 123 lines, sha256 `128352ce9669083c6077b7f12b2ad6e177d4775ca0633d6d92c3279d4fba605e`, elaborated against the baseline library on 2026-12-12 at 23:55:54 GMT, exit 0; nothing proved or defined there |
| the session's conformance file against the modules, on the first and on the final bytes | the session (item C1) | exit 0 both times, identical outputs |
| the printed types against the printed targets | the session (item C2) | 4 of 4 equal after the stated normalisation |
| A's statement against the audit's lines 124 to 137 | the subagent | equal character for character (2026-12-13 00:41:00 GMT) |
| the subagent's conformance file | the subagent | exit 0 (2026-12-13 00:35:19 GMT), the same output after the refactor and after the documentation correction |
| the signatures captured by the driver against `scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt` | the driver's rule W11 | byte for byte in both development runs and in the run of record; Lean printed that file for the subagent on 2026-12-13 at 01:01:16 GMT |

### 7.3 The focused driver

> {{QC:72|Provide fresh focused verification material following the accepted north-edge milestone, including its archive guard, source scan, exact-signature and audit checks, and targeted controls.}} {{QC:72|Inventory every new proof-module constant, including private and generated declarations, by exact kernel identity, kind and defining module.}} {{QC:72|Compare against an independent inventory of the compiled environment.}}

| file in `scripts/plateau_last_visit_support_arcs/` | role |
|---|---|
| `KernelAudit.lean` | lists every constant defined under `TurmiteLean.Highways.PlateauLastVisitSupportArcs`, with kernel identity, kind and axioms |
| `TheoremStatements.lean` | prints the four signatures with proof terms |
| `check_outputs.py` | scans the sources and checks the outputs, rules W1 to W11 |
| `expected_theorem_statements.txt` | Lean's own print of the four signatures, W11's reference |
| `verify_plateau_last_visit_support_arcs.sh` | runs them into a fresh destination behind the model's destination guard |

The subagent's `make_driver.py` made the four program files from those of `scripts/plateau_north_edge_history/` by 30
exact replacements with asserted counts, 97 applications in all (2026-12-13, clock entry 01:00:28 GMT): the module
path and the two forms of the tag (79); the module names in the import lines, the build command and the line counting
declarations by module (4); the count words and the target names (10); the line naming the model of the helpers and
the shell header (2); the description comment and the added `#check` lines (2). The fifth file is Lean's output for the
new `TheoremStatements.lean` (2026-12-13 01:01:15 to 01:01:16 GMT), copied once. The session's comparison with the model
after undoing the renames found only those kinds of hunk (item C5).

The descriptive comment in the shell driver's header and in line 4 of `TheoremStatements.lean` was replaced after
Phase 2: the wording that the Phase 2 brief prescribed was wrong about D (the session's failure 19); the session's first
two corrected wordings were stopped by the subagent's adversarial readings before any edit (its failures 21 and 22);
the third was applied in Phase 2d (2026-12-13 01:24:15 GMT). Only those comment lines changed. On the final bytes ran
development run 2 (01:24:51 to 01:25:10 GMT), the two shell controls (01:25:34 to 01:25:36 GMT) and the run of record.

The run of record (2026-12-13 01:49:48 to 01:50:09 GMT) exited 0 with the last line
`verify_plateau_last_visit_support_arcs: PASS`; its five outputs equal those of development run 2 byte for byte. Its
inventory is 33 theorems: 4 public, 15 declared private and 14 generated under private names; 15 in `LastVisit` (3, 6
and 6) and 18 in `SupportArcs` (1, 9 and 8). By script from its declarations table and axiom audit:

{{TABLE:inventory}}

The kernel identities are in `focused/plateau_last_visit_support_arcs_kernel_identities.txt`. Every dependency is
propext, Classical.choice or Quot.sound: 25 rows list all three, 6 list propext and Quot.sound, 1 propext alone, and 1,
the `Symbol` table, no axiom. The session's inventory and the subagent's agree on all 33 names, kinds, defining modules
and private flags, and so do the rows of the driver's table (items C3 and F1).

> {{QC:72|Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts.}}

The scan refuses in a module the words sorry, admit, axiom, native_decide, unsafe and implemented_by,
{{QM:scripts/plateau_last_visit_support_arcs/check_outputs.py:10-11|nor any of #eval,~~(plain substrings)}}, and, in
the code, declaration and command words, attributes and public theorems other than the four targets; the two modules
and the two Lean driver files pass it in the run of record (output line 223). The subagent's controls
(`subagent/controls/results.txt`), 56 invocations in Phase 2 (2026-12-13 01:05:15 to 01:06:11 GMT) and 2 in Phase 2d:

| invocations | expected | result |
|---|---|---|
| 38 runs of the checker on altered copies of the development run's outputs | C1, the genuine copy, exit 0; the others exit 1 with the rule their control names, except C23, an added control whose outcome was to be reported | C1 exit 0; 36 exit 1 as expected; C23 exit 0 (the limit below) |
| 16 runs of the source scan | C13 and C14g exit 0; nine exit 1; C17scan (a target made private, four runs) and C18 (a target's name declared in the other module) allowed either way | as expected; the five rows allowed either way pass the scan, and with one target's signature block absent or its record under a private name the checker refuses by W10 (C17sig) or W4 (C17inv) |
| 2 runs of the shell driver into a refused destination, and the same 2 in Phase 2d | exit 2, classes `exists` and `marker` | as expected; the listings before and after identical |

By the session's tabulation, 45 rows have the exit status and rule its brief fixed, none differs, 5 were allowed either
way and 6 were added by the subagent (items E1 and E2); the 54 rows on prepared inputs were not rerun after Phase 2d,
as none of their programs or references changed (a decision of the session, item E3). The limit that the added control
C23 shows: the checker's rule W9 accepts a public generated constant under a target, as the accepted model's rule does.
The two modules have none (item C3); this is a limit of the driver, not a defect found in the modules.

### 7.4 The exporter and nanoda check

> {{QC:72|Export the complete dependency closure from an isolated snapshot of the final sources, match the export to the compiled declarations and run pinned nanoda allowing only propext, Classical.choice and Quot.sound.}} {{QC:72|Include valid, ill-typed and forbidden-axiom fixtures and a rejected proof-body mutation for each public target.}} {{QC:72|Preserve commands, statuses, hashes and a complete evidence manifest.}}

The session ran this check, by its figures (items D1 to D7):

| step | result |
|---|---|
| the chain of eight steps, one process at a time under `nice -n 19`, in a workspace outside the repository | run twice: a development run on the bytes of the subagent's first hand-back (2026-12-13 00:45:17 to 00:50:06 GMT) and THE RUN OF RECORD on the final bytes (2026-12-13 01:10:39 to 01:15:29 GMT); the two exports have the same sha256; each run lay between a hand-back call of the subagent and the session's next message, and the session's copy of the subagent's record holds no tool call of the subagent between either pair of stamps (item D1') |
| the isolated snapshot | 191 source files, the two new modules and their import closure inside `TurmiteLean`, 191 modules compiled afresh; 191 of 191 equal the worktree's files, 189 tracked at `a3d09ee7` and equal to their blobs, 2 the new modules; the closed `TurmiteLean.Parity.ReplayTraversal` compiled as a dependency, its content displayed nowhere |
| the export | 27,346,880 bytes, 498,780 lines, sha256 `60d4d96b80aa92391effd97d3a982a8d8e2ce320f40faee4ee84501865d50858`, not committed |
| nanoda, allowing only propext, Classical.choice and Quot.sound | `Checked 3638 declarations with no errors`, exit 0, 0 bytes on standard error |
| the read-back by the reviewed comparator | 3,638 declaration records matched to the pinned import environment |
| what was checked | the dependency closure of the 33 constants of the two modules, all safe theorems, 29 with private names; axioms in the export Classical.choice, Quot.sound and propext and no other; 0 declarations outside the closure, 0 missing dependencies |
| the closures of the public theorems | A 3,619 declarations (15 new constants, 1,170 other constants of the project); B 3,593 (9, 1,151); C 3,601 (10, 1,158); D 3,342 (18, 1,014) |
| the fixtures, same binary and policy | valid: exit 0; ill-typed: exit 101; forbidden axiom: exit 1 |
| one proof-body mutation per public target, its body replaced by its own statement | exit 101 each, at export lines 498,780 (A), 494,130 (B), 498,552 (C) and 264,607 (D); the unmutated export's sha256 unchanged after each |
| the tools | lean4export, nanoda and lean each with the sha256 of the reviewed audit's committed manifest in `docs/m6_nanoda_audit_record_evidence/`, before and after the run |

Its standing, as item D states it: run by the session, which also fixed the statements and directed the work; nanoda
is independent of Lean's kernel in implementation and is fed by a separate exporter; the check is not independent of
the session, of Lean's elaborator or of the exporter, and covers the constants of the two modules and their dependency
closure and nothing else; it is not a third party's check, and it did not check the conformance examples, executable
behaviour, or whether a pair with the hypotheses exists (item D7). The subagent's three inventories, by its own Lean
command over the environment compiled in the worktree (2026-12-13 00:35:55, 00:38:19 and 00:54:42 GMT), and the
session's, from the fresh objects of its snapshot, come from different builds and rest on the same elaborator; the
subagent's first two preceded the session's first chain, and its first counted 35 constants, six of them public
generated auxiliaries of B and C, which led to the helper of section 4.

### 7.5 The eight inherited drivers

> {{QC:74|Run the eight inherited drivers serially~~before copying results into the new evidence:}}

{{CODEC:76-83}}

| run | script | start–end (2026-12-13) | exit | last line | lines |
|---|---|---|---|---|---|
| 1 | `scripts/verify_parity.sh`, in the disposable checkout | 01:31:56–01:40:39 | 0 | `verify_parity: PASS` | 1,267 |
| 2 | `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` | 01:44:42–01:45:10 | 0 | `verify_plateau_slide_failure: PASS` | 308 |
| 3 | `scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` | 01:45:43–01:46:03 | 0 | `verify_plateau_top_right_cell: PASS` | 200 |
| 4 | `scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh` | 01:46:27–01:46:46 | 0 | `verify_plateau_lower_row_separation: PASS` | 206 |
| 5 | `scripts/plateau_south_support_side/verify_plateau_south_support_side.sh` | 01:47:09–01:47:24 | 0 | `verify_plateau_south_support_side: PASS` | 219 |
| 6 | `scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh` | 01:47:47–01:48:06 | 0 | `verify_plateau_first_contact_visit_count: PASS` | 263 |
| 7 | `scripts/plateau_all_gap_sharing/verify_plateau_all_gap_sharing.sh` | 01:48:29–01:48:45 | 0 | `verify_plateau_all_gap_sharing: PASS` | 223 |
| 8 | `scripts/plateau_north_edge_history/verify_plateau_north_edge_history.sh` | 01:49:08–01:49:24 | 0 | `verify_plateau_north_edge_history: PASS` | 257 |

Each script ran once, serially, in the background under `nice -n 19`, in the forms the session's Phase 3 brief
prescribed: run 1 from the repository with the checkout's script and the destination
`docs/m2_last_visit_support_arcs_parity_outputs` relative to the checkout; runs 2 to 8 with repository-relative script
paths and fresh scratch destinations; each start after the end before it (item F1). No output line holds a warning or
an error. By the subagent's comparisons (2026-12-13 01:43:37 to 01:49:33 GMT) and the session's (01:57:03 GMT, item
F1), the 49 standard outputs are byte-identical to their blobs at `a3d09ee7` and to the working-tree files under
`docs/m2_north_edge_history_shortest_gap_evidence/`, at its root and in its seven focused folders. Run 1's captured
output differs from that folder's `verify_parity_output.txt`, which the commission leaves out of the fourteen, only in
Lake's progress lines (the subagent's comparison at 01:43:37 GMT, the session's at 01:58:38 GMT, item F2): 1,267 lines
against 1,182, each with 1,150 other lines, equal as multisets, 18 of them at another position (messages Lake prints
under the progress lines of three modules); 93 `Built` lines in this run, 84 under `TurmiteLean.Parity.` and 9 under
`TurmiteLean.Highways.`, and 24 `Replayed`, against 32 `Replayed` and no `Built`. Lake also compiled 6 modules in run 2
and 1 in run 7, and none in the other runs (the subagent's count).

The disposable checkout, made by the session's script outside the repository on 2026-12-13 from 01:27:45 to 01:27:58
GMT, after the eight new files were frozen (item F3), is a local clone of the worktree's one branch at `a3d09ee7` with
byte copies of the eight new files and a copy of the worktree's `.lake/build`: the session's design for the
commission's disposable checkout. It holds no untracked file of
the original checkout, and the destination did not exist in it before run 1 (also by the subagent's check, 2026-12-13
01:31:09 GMT). By modification times (item F3), run 1 wrote there its fourteen outputs, the six tracked
`scripts/*/TheoremStatements.lean` with unchanged content, and files under `.lake`; in the worktree no file outside
`.git` and `.lake` changed during Phase 3. The comparisons came before any copy was staged; the outputs stand in the
evidence folder as byte copies, each with its digest in the manifest. The new theorems' own evidence, `focused/` with
`focused_run/` and the session's `nanoda/`, stands apart from the eight inherited runs.

## 8. Preservation

The session took the worktree's baseline lists on 2026-12-12 from 23:54:30 to 23:54:50 GMT, before any new file
existed: the 12,380 tracked files with their sha256, and the 117 earlier archive directories under `docs/` with their
11,617 files (item G). The commission:

> {{QC:91|Make one additions-only local commit on the new branch, limited to the new proof modules, focused verification material, one report and this commission verbatim.}} {{QC:91|Preserve all 12,380 inherited paths including 838 Lean files, frozen M6, 1,321 docs/m6_* paths and 11,617 files in 117 prior archive directories.}} {{QC:91|Add nothing inside any prior archive.}}

The subagent's `shasum -a 256 -c` runs over the tracked list, inside its state checks of 2026-12-13 from 00:39:25 to
00:39:32, 01:06:33 to 01:06:40, 01:25:54 to 01:26:01 and 01:51:10 to 01:51:16 GMT, each printed 12,380 lines ending in
`: OK` and no other line; each check found only the new entries, nothing staged and `git diff --stat` empty. The
session's re-hash of all 12,380 tracked files after Phase 3 (2026-12-13 01:59:38 to 01:59:43 GMT) found each unchanged,
and its status check at 01:57:33 GMT found the three new entries only, nothing staged and, with ignored entries shown,
only `.lake/` besides (item G). So no inherited path had changed and no file had been added inside an earlier archive
at that time.

The original checkout: the subagent's logs record no read, listing, hash or entry of it, and its self-checks of Phases
1 and 2 state that it read, listed and searched nothing there; by the session's script over its copy of the subagent's
record, none of the 708 tool calls up to the fourth hand-back names the original checkout (item H' (c)). The
commission:
{{QC:5|Leave the original checkout, branch selection, index and build products alone.}}
{{QC:89|Report only the count and digest for that baseline.}} {{QC:89|Report extras by aggregate count only.}} The
session's read-only checks of it, on 2026-12-12 at 23:51:05 GMT and on 2026-12-13 at 01:59:52 GMT (item G2): HEAD
`a3d09ee7` on its own branch, nothing staged and no tracked file modified both times; the private baseline 1,514 files
with the listed content, its list's sha256 `e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c`;
additional untracked files, by aggregate count only, 151 at the first check and 450 at the second. New in this
milestone: the record, the two modules, the five driver files, the evidence folder and this report.

> {{QC:91|Verify the sole parent and compare full trees by path, mode and blob.}}

That comparison can only follow the commit: it is the session's check after the commit, reported to the author, and
this report cannot contain it. The last recheck of the private baseline before the commit is recorded in the evidence
folder (`orchestrator_checks/`), not here.

## 9. Limits, failures and unverified claims

(a) The commission's obligations, and what meets them:

| the commission | obligation | met by |
|---|---|---|
| opening | read `AGENTS.md`; verify the commits, the tracked worktree and index, the toolchain pin and the private baseline | the session (items A2 to A4); the subagent read `AGENTS.md` and checked HEAD, parent, branch and Lean's version in its Phase 1 |
| opening | a fresh local branch in an isolated linked worktree; the original checkout left alone; only tracked baseline sources and the new files | the session's one command (item A5); section 2; section 8 |
| section 1 | A, B and C with descriptive names in fresh sibling modules, checked against the audit's sections 3 and 6 | sections 3 and 4 |
| section 2 | D, checking the commission's argument | sections 3 and 5 |
| section 3 | independent examples, the exact four types, the two contract propositions, the captured signatures; examples kept apart from declarations | section 3.1 and the two conformance files |
| section 3 | three wordings superseded with citations, the audit and its record intact; what stays open; no existence claim | section 6 |
| section 4 | explicit builds and the repository build; focused material with guard, scan, signature and audit checks and controls; two inventories; export and nanoda with fixtures and mutations; commands, statuses, hashes and a manifest; the exclusions; the eight inherited drivers and the 49 comparisons; the private baseline | section 7; section 8; the evidence folder |
| section 4 | one additions-only local commit, sole parent and full-tree comparison, preservation, hand-back | section 8 up to this text; the commit, the comparison and the hand-back lie outside it |
| last paragraph | no stage evaluation; no empirical run, replay, simulation, Golly, M5 work or Addendum 4; Turmites and vant-hunts read-only; stop at the local commit; no push, tag or amend | (f) below; the subagent's logs record none of the excluded kinds |

Met in another form than the commission's words:

| the commission's words | the form |
|---|---|
| a fresh local proof branch in an isolated linked worktree | the branch ref and the worktree registration that creating the linked worktree added to the repository's shared git directory (item A5) |
| {{QC:72|Provide fresh focused verification material~~and targeted controls.}} | a focused driver directory under `scripts/` counted among that material |
| {{QC:74|For scripts/verify_parity.sh use a fresh ordinary directory under docs/ in a disposable checkout~~does not end in _evidence.}} | a local clone of the worktree with the new files copied in and a copied build directory (item F3) |
| the three clauses of Last(k), written out in the contracts | one hypothesis `hk` in B and C (item B2) |
| u < v in D | the binder `_huv` (item B4) |
| {{QC:45|Derive any required helper in the new module using accessible declarations.}} | also two private helpers of an accepted module proved again in `SupportArcs.lean` (section 5) |
| the nanoda check | its chain run twice (item D1) |
| {{QC:62|Supersede the following three wordings in the new report~~byte-for-byte intact.}} | text with citations (section 6) |
| the two contract propositions | Lean examples, not declarations (section 3.1) |

(b) What the driver does not establish. It audits only the 33 constants of the two new modules, and its traversal and
its checker rest on one environment under one toolchain, so they are not independent of each other. The scan is
lexical: it passes a module whose target is made private (C17scan; the checker's W4 then refuses the transcript) or
that declares a target's name in the other module (C18). W9 accepts a public generated constant under a target (C23).
W11 compares with a file that Lean printed in this milestone, not with the commission's text, which sections 3 and 7.2
check otherwise. The driver does not pin the bytes of the module files. And
{{QM:scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh:84|nothing but that exclusive mkdir protects against}}
a change of the file system between the guard's lookups and that `mkdir`.

(c) The nanoda check is the session's: independent of Lean's kernel in implementation, not of the session, and not of
Lean's elaborator and exporter (section 7.4).

(d) Failures and breaches, by party. The subagent, by its logs: 5 messages with more than one tool call (two Read calls
and two Edit calls in Phase 1, two Read calls twice in Phase 3, two Edit calls on a draft of this text in Phase 4,
logged 2026-12-13 02:36:09 GMT; none in Phase 5 up to this text). No command with a second `cd`; two commands of Phase 3 hold the letters cd only as
text. Relative repository paths: in operations only the nine forms that the Phase 3 brief prescribes and, in one
command of Phase 4, two object specifications of the form `<commit>:<path>` that the Phase 4 brief prescribes. File
names without their absolute paths in the log text that its commands appended: in Phases 1 to 3, ten commands, two in
Phase 1 (00:23:06 GMT, found by the session; 00:27:39 GMT, found by the subagent's audit of its logs in Phase 5), five
in Phase 2, one in Phase 2d and two in Phase 3, counted by its self-checks of those phases; in Phase 4, by that audit,
13 to 16 (13 clock entries, each from its own command, and three lines of its steps log that its logs do not tie to a
command), where its Phase 4 self-check counted none; in Phase 5, up to this text, six. None of the names of Phases 4
and 5 is a repository path. In Phase 1 two of its scripts read the audit file to compare A's signature, logged as a
possible breach. Failed commands: a development compile of A's module (exit 1, 00:16:51 GMT); the first conformance
run (exit 1, 00:34:53 GMT); two commands with status 1 only because a closing `grep -c` counted zero (from 00:38:33
GMT; 01:01:16 GMT); a diff command that failed in substance (01:00:37 GMT); in Phase 4 the first run of its staging
script (2026-12-13 02:55:19 GMT), which exited 1 before copying, its outputs kept under new names and the script rerun
once; in Phase 5, up to this text, one read-only grep that this shell refused for the complexity of its pattern (exit
2), redone at once with a simpler pattern; and the reruns its rules count, among them in Phase 5 two builds of this
version replaced (the first for a false account of Phase 5, the second for an incomplete account of Phases 1, 4 and 5)
and one rerun of its list of changes, the reruns after the first build and of the list logged late (2026-12-13
03:40:02 GMT). One figure of its Phase 1 log is wrong: 384 lines for its conformance file, where a count of 2026-12-13
02:28:31 GMT gives 383. Compaction, by its notes: at the start of Phase 2 the harness showed a note that instruction
files were re-read after the conversation was compacted (logged 2026-12-13 00:53:02 GMT); during run 1 of Phase 3,
between 01:31:56 and 01:40:39 GMT, not recognised at once and logged at 01:43:37 GMT, its rules and the brief re-read
before its next command; and in Phase 5, after it had read the session's three texts and written its staging script,
logged at 2026-12-13 03:37:34 GMT, its rules and the brief re-read before its next command.

The session, from its copy of the subagent's record (item H, copied 2026-12-13 01:56:23 GMT): 565 tool calls and 6
hand-back calls; 110 Bash calls, none without the leading `cd`, none with a second `cd`, no git mutation, no network
command; 31 calls that start Lake, Lean, the verifier or a focused driver, with 39 starts, all under `nice -n 19`, none
before the end of the one before it; 4 messages with more than one tool call; 160 error-flagged results, 2 before
Phase 3 (at 00:38:33 and 01:01:16 GMT) and 158 in Phase 3, 157 of them Read calls of an exit file that did not yet
exist and one refused Edit; 1 compaction mark, stamped 2026-12-13T01:37:21.265Z during run 1, none in Phases 1 to 2d.
Its audit of Phase 3 flags 9 commands with a relative repository path, the nine prescribed ones, not the log texts.
Item H' continues H from a copy of 2026-12-13 03:00:21 GMT. In Phase 4: 143 tool calls (Bash 56, Edit 36, Read 40,
Write 10, hand-back 1); 1 message with more than one tool call (two Edit calls); no error-flagged result; of the 56 Bash
calls none without the leading `cd`, none with a second `cd`, none with lean or lake as a command word, no git
mutation, no network command, no `rm`; all 46 Write and Edit calls under the subagent's scratch folder; of the 40 Read
calls none under the session's review folders and none of a closed module. Over the whole copy, from the launch to the
fourth hand-back: 708 tool calls (Bash 166, Edit 56, Read 457, Write 22, hand-back 7); 5 messages with more than one
tool call; 160 error-flagged results (Bash 2, Read 157, Edit 1; none after the Phase 4 message); 1 compaction mark, as
in H. The session's audit of the phase in which this version is written cannot be in this version; it goes into the
evidence folder (`process/orchestrator_transcript_audits.txt`, item H' (e)). Where the two accounts differ, both stand
as given: before Phase 3 the subagent lists the failed commands above and the session counts 2 error-flagged results;
in Phase 4 the subagent lists the failed first run of its staging script and the session counts no error-flagged
result; and the subagent noted a compaction at the start of Phase 2, where the session's copy holds no mark. The
compactions of the session's own context and the items of its failures list are counted in the evidence folder's
README, and the list itself is `process/my_failures.txt` (item H' (d)).

(e) What nobody verified. No party re-checked the proofs of inherited theorems by reading them: the subagent read
inherited sources, some with their proofs, to write its own proofs, not to check theirs; they are kernel-checked
through the builds and re-checked by nanoda as dependencies. The independent review's own text beyond what the
commission says of it: the subagent has not seen it, and item A1 states what the session received (section 2). The
paper audit's deductions beyond those that the four theorems formalise and the three wordings of section 6, among them
the half-edge argument of its item (4). Executable behaviour.

(f) No stage evaluation.

> {{QC:93|No stage evaluation anywhere, including scratch, #eval or #reduce.}}

The subagent's scans of the two modules (Phase 1, after the documentation correction, and in each driver run) passed a
token list that includes `#eval` and `#reduce`, and found as tactic words in the code only `omega`, on indices, times
and counts, and `decide`, on tables over `Parity` and `Symbol`. Its 14 scratch Lean files hold no `#eval` or `#reduce`
line (its count, 2026-12-13 02:28:31 GMT), and its inventory file reads the environment with one `run_cmd`, as
`KernelAudit.lean` does. By the session's figures, its fixed-targets file proves, defines and evaluates nothing (item
B1), and no stage, lap, walk or footprint is computed anywhere in its nanoda chain (item D7).

## 10. Evidence map

- `docs/m2_last_visit_support_arcs_instruction_verbatim.md`: the commission.
- `TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean` and
  `TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean`: the modules.
- `scripts/plateau_last_visit_support_arcs/`: the focused driver.
- `docs/m2_last_visit_support_arcs_evidence/`: the verifier's outputs at its root, with `verify_parity_output.txt` and
  `parity_run/`; `focused_f2_f3/`, `focused_top_right_cell/`, `focused_lower_row_separation/`,
  `focused_south_support_side/`, `focused_first_contact_visit_count/`, `focused_all_gap_sharing/` and
  `focused_north_edge_history/`, each with its `_run/` folder; `focused/` and `focused_run/`, the new driver;
  `repository_build_run/`; the session's `nanoda/`, `orchestrator_checks/` and `process/`; the subagent's `subagent/`;
  a README and a manifest.

To re-run the checks, each into a NEW destination: the verifier from the repository with the script of a disposable
checkout, its destination an ordinary directory under that checkout's `docs/` whose name does not end in `_evidence`;
the focused drivers from the repository root, each into a destination outside every evidence folder. The usage lines
have the form below; the verifier's gives `docs/<milestone>_evidence` as its
example destination, while the commission asks for a name that does not end in `_evidence`, so the first line follows
the run of record and the commission. The runs of record also used `nice -n 19`.

```
EVIDENCE=docs/<new folder> sh scripts/verify_parity.sh
EVIDENCE=<destination> sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh
EVIDENCE=<destination> sh scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh
EVIDENCE=<destination> sh scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh
EVIDENCE=<destination> sh scripts/plateau_south_support_side/verify_plateau_south_support_side.sh
EVIDENCE=<destination> sh scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh
EVIDENCE=<destination> sh scripts/plateau_all_gap_sharing/verify_plateau_all_gap_sharing.sh
EVIDENCE=<destination> sh scripts/plateau_north_edge_history/verify_plateau_north_edge_history.sh
EVIDENCE=<destination> sh scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh
```
