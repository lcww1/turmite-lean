# M2: last visit to the top-right cell and exclusion of two support arcs

Branch `lean/m2-last-visit-two-support-arcs-2026-12-12`; baseline `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471`, sole
parent `757cc56e45ef3dccad6243ed64e2ae40917d91c4`. Times are GMT, each with its date. The session is the
orchestrating Claude Fable 5.2 session; the subagent is the Claude Opus 5.5 subagent that wrote the two modules, the
focused driver and this first version of the text. Quotations stand between guillemets, tagged C with a line of the
commission (its line n is line n + 13 of `docs/m2_last_visit_support_arcs_instruction_verbatim.md`) or M2 with a
repository path and line, the lines of a span joined by single spaces. A declaration is cited as its name with
`path:line`, the line holding the name. Item A1 to item H are the session's figures, composed by script on
2026-12-13 at 02:10:13 GMT.

## 1. Status

Four public theorems are kernel-checked by the pinned Lean, version 4.34.1:
`topRight_cell_north_history_eq_natParity_last_pass` (the commission's A), `topRight_cell_last_pass_exchanged` (its
B) and `topRight_cell_side_history_eq_natParity_last_pass` (its C) in the module
`TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit`, and `not_both_entry_sides_support_of_gap_three` (its
D) in `TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs`. In the source, the proof of C applies B (line
245 of `LastVisit.lean`), and the proof of A takes its witness from the visited set at u through two private helpers
(line 283), then applies C at the south side and the second conjunct of the accepted F1 (lines 285 to 289). All four
are conditional on their hypotheses: none says that a pair of returns with those hypotheses exists, none says which
parity the last visiting lap k has at any pair, and D does not say that a cell with exactly one supporting entry
side exists at any pair. The two further propositions of the commission's section 3, the criterion with `k % 2 = 0`
and the mask equivalence `returnMask u v x ↔ ∃ s, labelDifference u v ⟨x, s⟩ = 1`, are checked as Lean examples in
two conformance files, the session's and the subagent's, and are not declarations of the library. The four
statements are proved as they were fixed before the first brief; the subagent found no difference between a proved
statement and the commission's words, and no obligation that this text can meet is left open (section 9). Section 6
supersedes three wordings of the paper audit, as the commission asks; that supersession is text with citations, not
a theorem. What stays open is P3: «At each shortest-gap tuple the remaining P3 question is whether admissibility
forces k even.»[C:68] «Neither the parity formula nor the support exclusion alone settles P3.»[C:68] The work is one
local commit on the new branch, made in an isolated linked worktree of the repository at the accepted commit.

## 2. Starting point

The baseline is commit `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471`; its sole parent is
`757cc56e45ef3dccad6243ed64e2ae40917d91c4`, whose sole parent is `0145710df90a1a7da935e727d1d2a663ade05bcd`, and at
the start no remote branch contained either of the first two (item A2: the session's read-only git queries on
2026-12-12 at 23:51:05 GMT in the original checkout, and again in the worktree on 2026-12-13). The blob
`lean-toolchain` at `a3d09ee7` reads `leanprover/lean4:v4.34.1` (item A2), and `lake env lean --version` printed
version 4.34.1 for the subagent in the worktree (2026-12-13 00:04:45 GMT). In the original checkout the session
found at the start HEAD `a3d09ee7`, nothing staged, no tracked file differing from the index and 12,380 paths in the
tree of HEAD, 838 of them Lean files and 1,321 under `docs/m6_*` (item A3). The commission: «Use a fresh local proof
branch at the exact accepted commit in an isolated linked worktree for this commission.»[C:5] The session made the
branch `lean/m2-last-visit-two-support-arcs-2026-12-12` and the linked worktree with one command,
`git worktree add -b`, on 2026-12-12 at 23:51:36 GMT; that command wrote the new branch ref with its reflog and the
worktree's registration into the repository's shared git directory, and the session wrote nothing else there and
nothing in the original checkout's working files, index or branch selection (item A5). The worktree started without
build products; the session built the baseline in it, `lake build` from 23:52:05 to 23:53:12 GMT (exit 0, 35 jobs)
and `lake build TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion` from 23:53:22 to 23:55:34 GMT (exit
0, 197 jobs), both on 2026-12-12 (item A5).

The commission's first paragraph reports a review: «The independent review accepts the main paper deductions at
a3d09ee7552b9c49e2bb9e47fb9b5db48547c471, sole parent 757cc56e45ef3dccad6243ed64e2ae40917d91c4, with three wording
corrections below.»[C:3] The subagent has not seen that review. Of the session, item A1 states that on 2026-12-12 at
21:31:11 GMT the author pasted into the session's chat a review of commit `a3d09ee7` whose opening sentence accepts
that commit as a paper-audit milestone subject to three wording corrections, that the session treated it as a review
and not as a commission, and that on 2026-12-12 at 23:41:24 GMT the author answered the session's question about
those corrections with the two words `Carry forward`. For what the review holds, this text relies on the
commission's own words.

The paper source of target A is `docs/m2_p3_north_edge_history_forcing_audit.md`: its section 6 states the lemma at
lines 124 to 137 as one worth proving next, and its section 3 derives it in item (4) and two consequences in item
(5). By that document's own standing it is a paper audit: «This is a paper audit by source reading and symbolic
reasoning.»[M2:docs/m2_p3_north_edge_history_forcing_audit.md:9] The commission: «Treat its new deductions and the
review argument in §2 below as proof proposals to check.»[C:9] Its section 2 holds the argument for D, which section
5 checks step by step.

The commission is recorded verbatim in `docs/m2_last_visit_support_arcs_instruction_verbatim.md` (106 lines, 21,402
bytes, sha256 `040a08db169dc1bedd279c9c85a69e77f383b7fef61654d1dcb02529f3d0a015`): its lines 1 to 12 are the
session's header and its lines 14 to 106 the commission's 93 lines. The seven new source files, as frozen on
2026-12-13 and run of record (the subagent's script):

| file | lines | bytes | sha256 |
|---|---:|---:|---|
| `TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean` | 295 | 22644 | `c049bbe4db88ad0778b0199a0bea2bc3422e2339517ec0d0900db92f9c51436c` |
| `TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean` | 270 | 18573 | `43a31aaea0f973c5846a90d5dd1991f17ee547a7fe4b6ddd6ede2fe55d9cbe33` |
| `scripts/plateau_last_visit_support_arcs/KernelAudit.lean` | 82 | 5553 | `4f1e8dc545256177968ed9fcd1206318735f4cc10dda46ed3f7e5611cf0d9f24` |
| `scripts/plateau_last_visit_support_arcs/TheoremStatements.lean` | 12 | 1854 | `76b1093f03a899694f60a4d5036edeb98799bb2b6a3bda43f895b696c86affa6` |
| `scripts/plateau_last_visit_support_arcs/check_outputs.py` | 527 | 29610 | `b1b111872a99e8ebf2c87ac89aa40763e6ecec7d279096ae5f4e0bfd95db7807` |
| `scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt` | 142 | 8990 | `d52aa2322a5bff0b8e2015ad7cce37a1d3f1bf90f768006d120a096a9e34b190` |
| `scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh` | 522 | 36429 | `9176a8fac85bf2ae429cba384148787ded1fd6af435cb0462bb0134ff1fcc087` |

No existing file of the repository is changed: the worktree's status lists only the three new entries,
`git diff --stat` is empty, and every one of the 12,380 tracked files keeps its baseline digest (section 8).

## 3. The four theorems and their contracts

A, B and C stand in `TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean`, import path
`TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit`; D stands in
`TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean`, import path
`TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs`. Each module has one import line, of an accepted
module: `LastVisit.lean` line 1 imports `TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory` and
`SupportArcs.lean` line 1 imports `TurmiteLean.Highways.PlateauFirstContact.Bounds`, so neither module imports the
other. The repository's root module `TurmiteLean.lean` imports neither: none of its 29 import lines names `Highways`
or `PlateauLastVisitSupportArcs` (the subagent's count, 2026-12-13 02:19:46 GMT). The hypotheses in order and the
conclusions, the latter in words:

| theorem | hypotheses, in order | conclusion, in words |
|---|---|---|
| A, lines 267 to 280 | `(u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (c : Cell)`, then `hc`, the top-right conjunction with F written out | some k satisfies the three clauses of Last(k), and the history label of qN at u is `natParity (k + 1)` |
| B, lines 196 to 210 | the same seven, then `(k : Nat)` and `hk`, the three clauses of Last(k) as one conjunction | `Exchanged (lapIter k Parity.blank) c` |
| C, lines 229 to 243 | the same nine as B | for every side s, the history label of `⟨c, s⟩` at u is `natParity (k + 1)` |
| D, `SupportArcs.lean` lines 252 to 255 | `(u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (_huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (x : Cell)` | δ = `labelDifference u v` is not 1 at both entry sides of x |

The elaborated statements, verbatim: Lean's own print with fully qualified names and proof terms, copied by script
from `focused/plateau_last_visit_support_arcs_theorem_statements.txt` of the new driver's run of record.

```
TurmiteLean.Highways.PlateauLastVisitSupportArcs.topRight_cell_north_history_eq_natParity_last_pass : ∀ (u v : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          ∀ (c : TurmiteLean.Cell),
            (c ∈
                  TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                    (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                      (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned) u)
                    (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                      (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned) v) ∧
                (∀ (d : TurmiteLean.Cell),
                    d ∈
                        TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                          (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                            (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                            u)
                          (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                            (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                            v) →
                      d.snd ≤ c.snd) ∧
                  ∀ (d : TurmiteLean.Cell),
                    d ∈
                        TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                          (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                            (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                            u)
                          (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                            (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                            v) →
                      d.snd = c.snd → d.fst ≤ c.fst) →
              ∃ k,
                k < u ∧
                  0 < TurmiteLean.Parity.visitCount (TurmiteLean.Parity.lapIter k TurmiteLean.Parity.blank) c ∧
                    (∀ (m : Nat),
                        k < m →
                          m < u →
                            TurmiteLean.Parity.visitCount (TurmiteLean.Parity.lapIter m TurmiteLean.Parity.blank) c =
                              0) ∧
                      TurmiteLean.Parity.historyParity TurmiteLean.Parity.blank TurmiteLean.Parity.blank_blockAligned u
                          { cell := (c.fst, c.snd + 1), side := TurmiteLean.Side.south } =
                        TurmiteLean.Parity.natParity (k + 1)
TurmiteLean.Highways.PlateauLastVisitSupportArcs.topRight_cell_last_pass_exchanged : ∀ (u v : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          ∀ (c : TurmiteLean.Cell),
            (c ∈
                  TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                    (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                      (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned) u)
                    (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                      (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned) v) ∧
                (∀ (d : TurmiteLean.Cell),
                    d ∈
                        TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                          (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                            (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                            u)
                          (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                            (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                            v) →
                      d.snd ≤ c.snd) ∧
                  ∀ (d : TurmiteLean.Cell),
                    d ∈
                        TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                          (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                            (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                            u)
                          (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                            (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                            v) →
                      d.snd = c.snd → d.fst ≤ c.fst) →
              ∀ (k : Nat),
                (k < u ∧
                    0 < TurmiteLean.Parity.visitCount (TurmiteLean.Parity.lapIter k TurmiteLean.Parity.blank) c ∧
                      ∀ (m : Nat),
                        k < m →
                          m < u →
                            TurmiteLean.Parity.visitCount (TurmiteLean.Parity.lapIter m TurmiteLean.Parity.blank) c =
                              0) →
                  TurmiteLean.Parity.Exchanged (TurmiteLean.Parity.lapIter k TurmiteLean.Parity.blank) c
TurmiteLean.Highways.PlateauLastVisitSupportArcs.topRight_cell_side_history_eq_natParity_last_pass : ∀ (u v : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          ∀ (c : TurmiteLean.Cell),
            (c ∈
                  TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                    (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                      (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned) u)
                    (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                      (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned) v) ∧
                (∀ (d : TurmiteLean.Cell),
                    d ∈
                        TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                          (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                            (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                            u)
                          (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                            (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                            v) →
                      d.snd ≤ c.snd) ∧
                  ∀ (d : TurmiteLean.Cell),
                    d ∈
                        TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                          (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                            (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                            u)
                          (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                            (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                            v) →
                      d.snd = c.snd → d.fst ≤ c.fst) →
              ∀ (k : Nat),
                (k < u ∧
                    0 < TurmiteLean.Parity.visitCount (TurmiteLean.Parity.lapIter k TurmiteLean.Parity.blank) c ∧
                      ∀ (m : Nat),
                        k < m →
                          m < u →
                            TurmiteLean.Parity.visitCount (TurmiteLean.Parity.lapIter m TurmiteLean.Parity.blank) c =
                              0) →
                  ∀ (s : TurmiteLean.Side),
                    TurmiteLean.Parity.historyParity TurmiteLean.Parity.blank TurmiteLean.Parity.blank_blockAligned u
                        { cell := c, side := s } =
                      TurmiteLean.Parity.natParity (k + 1)
TurmiteLean.Highways.PlateauLastVisitSupportArcs.not_both_entry_sides_support_of_gap_three : ∀ (u v ρ : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          TurmiteLean.Highways.PlateauFirstContact.FirstSinglePass u v ρ →
            v = u + ρ + 3 →
              ∀ (x : TurmiteLean.Cell),
                ¬(TurmiteLean.Highways.PlateauSeparation.labelDifference u v
                        { cell := x, side := (TurmiteLean.Parity.entryPair (TurmiteLean.oddColour x)).fst } =
                      1 ∧
                    TurmiteLean.Highways.PlateauSeparation.labelDifference u v
                        { cell := x, side := (TurmiteLean.Parity.entryPair (TurmiteLean.oddColour x)).snd } =
                      1)
```

The commission's notation: «Write σₘ = lapIter m Parity.blank, Tₘ = tiling σₘ, hₘ(p) = historyParity Parity.blank
blank_blockAligned m p, and t(i) = returnTime Parity.blank blank_blockAligned.finiteRotorSupport i.»[C:9] «For
targets A–C take u v : Nat, u % 2 = 1, v % 2 = 1, u < v and BlankReturnDataEq u v.»[C:11] «Prescribe c : Cell with
exactly the F1 conjunction, writing F = walkFootprint Parity.blank (t u) (t v):»[C:11]

```
  c ∈ F ∧ (∀ d ∈ F, d.2 ≤ c.2) ∧ (∀ d ∈ F, d.2 = c.2 → d.1 ≤ c.1).
```

«Write qS = ⟨c, Side.south⟩, qN = ⟨(c.1, c.2 + 1), Side.south⟩.»[C:15] «Use the following abbreviation only to read
this prompt. Write its three clauses out in the contracts.»[C:15]

```
  Last(k) ≡ k < u ∧ 0 < visitCount σₖ c ∧
    (∀ m, k < m → m < u → visitCount σₘ c = 0).
```

The statements write all of this out. The modules declare theorems only, so no definition is declared for the
conjunction, for qS, for qN or for Last(k); F, t(i), σₘ and hₘ appear expanded. In B and C the three clauses of
Last(k) form ONE hypothesis `hk`, a conjunction of the three in the commission's order (a decision of the session,
item B2). In A they are the first three conjuncts under the existential, exactly as the audit's lines 124 to 137
have them (items B3 and C2). The commission's sentences on the contracts, answered from the statements:

- «A. Prove topRight_cell_north_history_eq_natParity_last_pass exactly as proposed in the audit, lines
  124–137:»[C:20] Lines 267 to 280 of `LastVisit.lean` equal the audit's lines 124 to 137 character for character,
  the last followed by ` := by` (the subagent's comparison by script, 2026-12-13 00:41:00 GMT).
- «B. For every prescribed k : Nat satisfying Last(k), prove Exchanged σₖ c.»[C:26] B takes `k` and `hk` and
  concludes `Exchanged (lapIter k Parity.blank) c`.
- «C. For every prescribed k : Nat satisfying Last(k), prove»[C:28] the line below; C concludes it with
  `historyParity Parity.blank blank_blockAligned u ⟨c, s⟩` for hᵤ(⟨c,s⟩).

```
  ∀ s : Side, hᵤ(⟨c,s⟩) = natParity (k + 1).
```

- «A supplies its own witness.»[C:32] A is an existential, and its proof builds the witness from the visited set at
  u.
- «B and C apply to any qualifying k without assuming exchange, the history value or passage through a specified
  side.»[C:32] `hk` is the only hypothesis on k: neither statement assumes `Exchanged`, a label value or `OnGamma`
  at a named side.
- «For all three, use F1's full scope without ρ, FirstSinglePass, a gap condition, a slide hypothesis or
  terminality.»[C:32] A, B and C have exactly the hypotheses of F1,
  `topRight_cell_even_and_south_history_eq_north_history`
  (`TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean:206`), with `k` and `hk` added in B and C.
- «Last(k) concerns visits to the cell c.»[C:32] «The existing LastContact concerns an entire component.»[C:32] The
  clauses of `hk` are about `visitCount (lapIter m Parity.blank) c`, the number of arcs of the cell c on the origin
  curve, counted on its two entry sides by `visitCount` (`TurmiteLean/Parity/Lap.lean:70`); `LastContact` occurs in
  no statement.
- «The final lap visiting c can use the south side even if no earlier lap carried qN.»[C:32] `hk` names no side, and
  C holds for every side.
- «The formula concerns the actual counters at t(u).»[C:34] By its definition `historyParity`
  (`TurmiteLean/Parity/DecisionDomains.lean:269`) is the parity of the counter of the actual walk at the return
  time.
- «D. Keep odd u and v, u < v and BlankReturnDataEq u v. Add ρ : Nat, FirstSinglePass u v ρ and v = u + ρ +
  3.»[C:38] «For every x : Cell prove»[C:38] the lines below; D has these hypotheses and binds `x` last.

```
  ¬ (δ ⟨x, (entryPair (oddColour x)).1⟩ = 1 ∧
     δ ⟨x, (entryPair (oddColour x)).2⟩ = 1).
```

- «This is global over the lattice.»[C:43] «Omit c and its top-right hypothesis entirely.»[C:43] D names no cell c
  and makes no assumption on `x`.
- «Allow both slide outcomes, every admissible ρ, either history value, and both possibilities for whether the two
  arcs lie on the same base curve.»[C:43] D has no hypothesis on `BlankReturnDataEq (u + 2) (v + 2)` or its
  negation, none on ρ beyond `FirstSinglePass u v ρ` and the gap, none on a label and none on curve connection.
- «In particular, assuming returnMask u v x would make this target trivial and would lose the case at issue.»[C:43]
  D has no hypothesis on `returnMask`.

Two further points on D. Its hypothesis `u < v` is named `_huv` in the source because the proof does not use it: it
follows from `v = u + ρ + 3`. The commission prescribes it and it is part of the theorem's type as fixed; keeping
that name is a decision of the session (item B4). And D has no hypothesis on `returnMask`, on a slide, on a history
value or on curve connection.

### 3.1 The contract examples

> «Write independent Lean examples importing the public theorems.»[C:51] «Check the exact four types.»[C:51] «Extract k once from A and apply B and C to that witness.»[C:51] «Under the shortest-gap hypotheses combine A with the accepted F2 (GapThreeCriterion.lean:225) to check, for the same c and k,»[C:51]

```
  (∃ z : Cell, ∃ s : Side, Tᵤ.CurveConnected qS ⟨z,s⟩ ∧ 0 < visitCount σᵣ z)
    ↔ k % 2 = 0.
```

> «The visit is to z.»[C:56] «Also derive from D and admissibility, at arbitrary x, the contract example»[C:56]

```
  returnMask u v x ↔ ∃ s : Side, labelDifference u v ⟨x,s⟩ = 1.
```

> «Use arc constancy to pass from an arbitrary side to its entry representative.»[C:60] «Capture the examples, their results and the fully elaborated public signatures.»[C:60]

The session's conformance file (item C1) has 238 lines and sha256
`746fbdbf848fad8ed836c9b8a2ed4e8ab52652b3404238073ca7a5e04869af33`. The session wrote it from its own fixed targets
(file time 2026-12-13 00:05:58 GMT, before the subagent's first hand-back, stamped 2026-12-13T00:44:17Z) and did not
change it afterwards; it imports the two new modules and
`TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion`. The session compiled it with the pinned Lean
twice, on the bytes of the subagent's first hand-back (2026-12-13 00:50:18 GMT) and on the final bytes (2026-12-13
01:27:38 GMT): each time exit 0 with empty standard error and no line holding `error` or `warning`, and the two
outputs are identical (79 lines, sha256 `9da991bef22f9f1afa969b54e13b5de0f6c11b01091eb9520e44e82f6ac86db1`). Its 13
examples, by the line each begins at: the exact four types at 19, 34, 50 and 66, each fixed proposition, cut from
the targets file by script, closed by the bare theorem; B and C with the three clauses of Last(k) as three separate
hypotheses at 73; from C twice, that any two sides of c carry the same label at u, at 85; from C, that two
last-visit indices k and k' have `natParity (k + 1) = natParity (k' + 1)`, at 96; the first contract proposition at
109, where ONE k is taken from A, B and C are applied to that k, A's value is kept and, with F2, the visit holds
exactly when `k % 2 = 0`; the same equivalence for every last-visit index k, through C at the south side, the second
conjunct of F1 and F2, at 147; the second contract proposition at 170; D as an implication between the two entry
sides at 203; and the scope examples at 215 and 221, D at ρ = 0 and D with a slide hypothesis or its negation
present and unused. Lines 229 to 236 print the four signatures and their axioms, each
`[propext, Classical.choice, Quot.sound]`.

The subagent's conformance file (`subagent/phase1/conform_2.lean.txt`, 383 lines, 23 examples) was generated by its
script from the session's targets file. Part 1 holds the exact four types, each fixed proposition copied by the
script and closed by `@name`, and the two contract propositions as examples proved from the public theorems: for the
first, k is taken once from A, B and C are applied to it and F2 is applied at the same u, v, ρ and c. Part 2
restates the four types in the commission's notation (local abbreviations of the scratch file) and adds the
one-witness example (B and C at the four literal sides), the criterion for A's k and for every k with Last(k), two
examples that read A's equation as the parity of the counter at t(u), and eight scope examples: B and C with an
unused ρ, `FirstSinglePass` and three gap relations, B and C at k + 1 = u, D with a slide hypothesis or its negation
unused, D at ρ = 0, and every cell either in the mask or carrying 0 at both entry sides. Part 3 prints the four
signatures, plainly and with proof terms, and their axioms, each `[propext, Classical.choice, Quot.sound]`. Its run
of 2026-12-13 00:35:17 to 00:35:19 GMT exited 0 with no error or warning line (output 266 lines); the runs after the
refactor (00:38:20 GMT) and after the documentation correction (00:54:29 GMT) printed the same bytes. A first file,
`conform.lean`, failed at 00:34:53 GMT with six errors asking for `noncomputable` on six scratch abbreviations; it
is kept with its output.

Every item of this subsection is an `example`, or a print command, in a file outside the library, elaborated by the
pinned Lean against the compiled modules; none is a declaration of the repository, and the four public theorems
named at the head of this section are the only public declarations this milestone adds.

The two derived examples use these inherited declarations, as displayed by the subagent on 2026-12-13. The criterion
uses F2, `topRight_cell_visit_iff_north_history_odd_of_gap_three`
(`TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean:225`), and, for every k with Last(k), the
second conjunct of F1. The mask example uses `labelDifference_admissible`
(`TurmiteLean/Highways/PlateauSeparation/Shadow.lean:59`), whose value is an `AdmissibleChange`
(`TurmiteLean/Parity/AdmissibleChange.lean:63`) with the field `arc_constant`
(`TurmiteLean/Parity/AdmissibleChange.lean:67`). From an arbitrary side s to its entry representative pass
`arcEntry` (`TurmiteLean/Parity/Symbols.lean:87`), the entry side on the same tile arc as s, with `arcEntry_mem`
(`TurmiteLean/Parity/Symbols.lean:103`), `arcEntry_entry` (`TurmiteLean/Parity/Symbols.lean:100`) and
`entry_iff_pair` (`TurmiteLean/Parity/Symbols.lean:96`); `returnMask`
(`TurmiteLean/Highways/PlateauSeparation/Shadow.lean:55`) is `changeMask`
(`TurmiteLean/Parity/AdmissibleChange.lean:78`) of δ, and the subagent's file also uses `parity_eq_one_of_ne`
(`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:54`).

## 4. Proofs of A, B and C

Each sentence of the commission's route, its line 34, against the lines of `LastVisit.lean` where it happens and the
inherited declarations used, as displayed by the subagent on 2026-12-13:

| the commission | `LastVisit.lean` | inherited declarations |
|---|---|---|
| «One route proves B and C first.»[C:34] | B at 196 to 221, C at 229 to 258, A at 267 to 289; C applies B at 245 | — |
| «Footprint membership, W_visited_iff, W_returnTime_visited and equal visited sets put c in the visited set at u.»[C:34] | `footprint_cell_visited_at_u`, 119 to 136 | `mem_walkFootprint` (`TurmiteLean/Parity/NonRepetition.lean:62`) at 125; `W_visited_iff` (`TurmiteLean/Parity/History.lean:84`) at 130; `W_returnTime_visited` (`TurmiteLean/Parity/Returns.lean:203`) at 132; the visited conjunct of `blankReturnDataEq_iff` (`TurmiteLean/Parity/ReturnDataBridge.lean:64`) at 134 |
| «Use visited_gammaCells and exists_greatest_below (Parity/ContactIndex.lean:64,102) with gammaCell_iff to obtain k.»[C:34] | `exists_last_visiting_lap`, 139 to 150 | `visited_gammaCells` (`TurmiteLean/Parity/ContactIndex.lean:64`) and `exists_greatest_below` (`TurmiteLean/Parity/ContactIndex.lean:102`) at 145; `gammaCell_iff` (`TurmiteLean/Parity/Companions.lean:43`) at 146 and 149 |
| «Zero visits on k < m < u preserve the symbol from k + 1 to u.»[C:34] | `last_interval_zero_visits`, 184 to 187, and `symbol_const_of_zero_visits`, 153 to 161, applied at 216 to 219 | `iter_symbol` (`TurmiteLean/Parity/Transport.lean:132`) and `lapIter_add` (`TurmiteLean/Parity/DecisionDomains.lean:32`); `lapIter_succ'` (`TurmiteLean/Parity/Returns.lean:112`) at 218 |
| «F1 (PlateauNorthEdgeHistory/ColumnHistory.lean:206) gives evenness at u.»[C:34] | 213 to 214, the first conjunct | `topRight_cell_even_and_south_history_eq_north_history` (`TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean:206`) |
| «A single pass at k must therefore start on an odd symbol, and a double pass exchanges automatically (Parity/Lap.lean:153).»[C:34] | `exchanged_of_visit_even_after`, 169 to 181, applied at 221; `parity_eq_one_of_add_one_eq_zero`, 164 to 166 | `visitCount_cases` (`TurmiteLean/Parity/Lap.lean:79`); `parity_add` (`TurmiteLean/Parity/Symbols.lean:45`) and `parity_increment_one` (`TurmiteLean/Parity/Symbols.lean:51`) at 178; `exchanged_single_iff` (`TurmiteLean/Parity/Lap.lean:167`) at 176; `exchanged_of_double` (`TurmiteLean/Parity/Lap.lean:164`) at 181; both read off `exchanged_iff` (`TurmiteLean/Parity/Lap.lean:153`) |
| «Use historyParity_succ_gammaCell (Parity/ContactParity.lean:137) and historyParity_blank_const_off_gamma (PlateauFirstContact/Bounds.lean:69) for all four sides.»[C:34] | C, 248 to 258, for an arbitrary side `s` (`intro s` at 248) | `historyParity_succ_gammaCell` (`TurmiteLean/Parity/ContactParity.lean:137`) at 251; `visitCount_zero_iff` (`TurmiteLean/Parity/Lap.lean:183`) at 255; `historyParity_blank_const_off_gamma` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:69`) at 256 |
| «Account for the empty intervening interval k + 1 = u.»[C:34] | no separate case: at k + 1 = u the length `u - (k + 1)` is 0 (187), and 217 and 256 apply their lemmas at length zero | the same two lemmas |
| «Obtain A using the south instance and F1 at the same c.»[C:34] | 282 to 289: the witness at 282 to 283, C at `Side.south` at 285 to 286, the second conjunct of F1 at 287 to 288, the two joined at 289 | `topRight_cell_even_and_south_history_eq_north_history` (`TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean:206`) |

The six private helpers, their statements copied by script:

```
private theorem footprint_cell_visited_at_u (u v : Nat) (h : BlankReturnDataEq u v) (c : Cell)
    (hmem : c ∈ walkFootprint Parity.blank
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)) :
    visitedIter u Parity.blank emptyVisited c = true := by
```

From `c ∈ F`, `mem_walkFootprint` gives a time t u + n before t v at which the head is at c. `W_visited_iff` at the
time t v puts c in the visited set of the actual walk at that time, `W_returnTime_visited` makes that the stage
visited set at the return v, and the visited conjunct of `BlankReturnDataEq u v` carries it to u. The value read is
the visited set; the hypotheses used are `h` and the first conjunct of `hc`.

```
private theorem exists_last_visiting_lap (u : Nat) (c : Cell)
    (hvis : visitedIter u Parity.blank emptyVisited c = true) :
    ∃ k, k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧
      (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0) := by
```

`visited_gammaCells` at the index u gives a lap j < u whose origin curve passes c, and `exists_greatest_below` the
greatest such lap k. `gammaCell_iff` turns this into a positive visit count of c read in the stage field at k and,
for every m strictly between k and u, into a visit count 0 read in the stage field at m.

```
private theorem symbol_const_of_zero_visits (i n : Nat) (x : Cell)
    (hz : ∀ m, m < n → visitCount (lapIter (i + m) Parity.blank) x = 0) :
    lapIter (i + n) Parity.blank x = lapIter i Parity.blank x := by
```

`lapIter_add` splits the iteration at i, and `iter_symbol` keeps the symbol of a cell that the laps in between do
not visit. Both indices are variables.

```
private theorem parity_eq_one_of_add_one_eq_zero (a : Parity) (h : a + 1 = 0) : a = 1 := by
```

A table over the two values of `Parity`, closed by `decide`.

```
private theorem exchanged_of_visit_even_after (σ : SymbolField) (x : Cell) (hpos : 0 < visitCount σ x)
    (heven : parity (lapSymbols σ x) = 0) : Exchanged σ x := by
```

The visit count is 0, 1 or 2 by `visitCount_cases`; 0 contradicts `hpos`. For a single pass the symbol after the lap
is the symbol before it plus `increment 1`, so an even symbol after it forces an odd one before it, and
`exchanged_single_iff` gives the exchange; a double pass exchanges by `exchanged_of_double`.

```
private theorem last_interval_zero_visits (u k : Nat) (c : Cell) (hku : k < u)
    (hzero : ∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0) :
    (∀ m, m < u - (k + 1) → visitCount (lapIter (k + 1 + m) Parity.blank) c = 0) ∧ k + 1 + (u - (k + 1)) = u :=
```

The laps strictly between k and u are re-indexed as k + 1 + m with m < u − (k + 1), and k + 1 + (u − (k + 1)) = u;
`omega` proves both on the variable indices. The helper exists so that no body of a public theorem calls `omega`: in
the subagent's first inventory, before this helper, six generated constants of B and C were public.

B, step by step: from `hk` it takes the three clauses (211); F1's first conjunct at the same u, v and c gives that
the symbol of c read in the stage field at u is even (213 to 214); the laps k + 1 to u − 1 do not visit c, so that
symbol is the symbol at k + 1, which `lapIter_succ'` and the definition of `lapSymbols`
(`TurmiteLean/Parity/Lap.lean:84`) make the symbol at k plus the increment of the visit count at k (216 to 219); and
the helper above yields the exchange (221). C, for each side s: c is a cell of the origin curve of the lap k (250);
`historyParity_succ_gammaCell` at j = k gives the label at the return k + 1 as an `if` whose condition holds by B
(251 to 252), so the label is `natParity (k + 1)` there; no side of c lies on the origin curves of the laps k + 1 to
u − 1 (254 to 255); and `historyParity_blank_const_off_gamma` carries the label from the return k + 1 to the return
u (256 to 258). The values read are: the visit counts at k and between k and u, the symbol of c at u (in F1), the
label at the return k + 1 and the label at the return u, both the parity of the counter of the actual walk at the
return time. A uses the same hypotheses as F1 and no other.

Where the proof departs from the commission's route, by the source as read now (the subagent's first hand-back is
not among its logs): the laps strictly between k and u are re-indexed in a private helper; the exchange is read off
`exchanged_single_iff` and `exchanged_of_double`, two lemmas proved from `exchanged_iff`, not from `exchanged_iff`
directly; the four sides are one argument for an arbitrary side, not four; and the empty interval needs no case of
its own. Each is a choice of form; the steps are the route's.

The audit derives A on paper in item (4) of its section 3: «By visited_gammaCells (ContactIndex.lean:64–65) and
exists_greatest_below (ContactIndex.lean:102–103) there is a greatest k★ < u with c a cell of
Γ_{k★}.»[M2:docs/m2_p3_north_edge_history_forcing_audit.md:61] It writes k★ for the commission's k. Its next step,
«so qS ∈ Γ_{k★} or qN ∈ Γ_{k★} (onGamma_cross)»[M2:docs/m2_p3_north_edge_history_forcing_audit.md:61], followed by
its label law (T1) for that half-edge, ends with «F1 transfers it: hᵤ(qN) = hᵤ(qS) = natParity (k★ +
1).»[M2:docs/m2_p3_north_edge_history_forcing_audit.md:61] Item (5): «The lap k★ exchanges c: σᵤ c = σ_{k★+1} c (no
visit between; Lap.lean:84–85, Symbols.lean:48, Returns.lean:112) is even by F1, so a single pass at k★ met an odd
symbol, and a double pass exchanges anyway (exchanged_iff,
Lap.lean:153–154).»[M2:docs/m2_p3_north_edge_history_forcing_audit.md:62] «So every side of c has the label
natParity (k★ + 1) at the return k★ + 1 (historyParity_succ_gammaCell, ContactParity.lean:137–140) and at u
(Bounds.lean:69).»[M2:docs/m2_p3_north_edge_history_forcing_audit.md:62] The commission asked for these deductions
to be checked as proposals. The check found the following. B and C formalise item (5) step for step, and no step of
item (5) needed a repair. A is obtained from C and F1, by the commission's route; the half-edge argument of item
(4), through `onGamma_cross`, the mate law and (T1), is not formalised here and is neither confirmed nor refuted by
this milestone. The steps that item (4) shares with the proof, c in the visited set at u, the greatest lap below u
by `visited_gammaCells` and `exists_greatest_below`, and no side of c on the origin curves strictly between, are
formalised without change.

## 5. Proof of D

Each sentence of the commission's argument, its lines 45 and 47, against the lines of `SupportArcs.lean` and the
inherited declarations used, as displayed by the subagent on 2026-12-13 (`labelDifference_zero_on_gamma` writes i, j
and τ for u, v and ρ):

| the commission | `SupportArcs.lean` | inherited declarations |
|---|---|---|
| «Check this argument.»[C:45] | the whole proof, 246 to 266, with its helpers | — |
| «For any fixed half-edge with δ = 1, labelDifference_zero_on_gamma (Bounds.lean:93) excludes carriage on every lap u through r inclusive.»[C:45] | 161 to 167 (and 121 to 125) | `labelDifference_zero_on_gamma` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:93`), `parity_one_ne_zero` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:62`) |
| «The remaining laps before v are r + 1 and r + 2.»[C:45] | 131: `v = u + ρ + 1 + 1 + 1` from `hgap` | — |
| «The actual history update forces carriage on exactly one of those two.»[C:45] | `onGamma_succ_xor_succ_succ`, 115 to 151 | `historyParity_blank_const_off_gamma` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:69`) at 127; `history_label_succ` (proved again, 102 to 112) at 129 and 130; `gammaParity_of` (`TurmiteLean/Parity/Lap.lean:105`) and `gammaParity_of_not` (`TurmiteLean/Parity/Lap.lean:107`) at 146 and 150 |
| «The private onGamma_succ_xor_succ_succ in PlateauFirstContactVisitCount/ShortestGap.lean:303–338 gives the general argument.»[C:45] | proved again at 115 to 151 | `onGamma_succ_xor_succ_succ` (`TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean:303`), lines 303 to 339 |
| «Derive any required helper in the new module using accessible declarations.»[C:45] | the nine private helpers, 102 to 244 | the private originals cannot be reached from another module |
| «The public top-right specialisation alone has insufficient scope.»[C:45] | not used | `topRight_cell_onGamma_succ_xor_succ_succ` (`TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean:481`), about one side of a prescribed top-right cell |
| «Apply this to both fixed entry sides under the negated conclusion.»[C:47] | 256, then `visitCounts_of_both_entry_sides`, 178 to 197 (184 to 187) | — |
| «They depend on the colour of x and count its two arcs in every tiling (Parity/Symbols.lean:84, Parity/Lap.lean:70).»[C:47] | 193 and 196, `unfold visitCount` | `entryPair` (`TurmiteLean/Parity/Symbols.lean:84`), `visitCount` (`TurmiteLean/Parity/Lap.lean:70`) |
| «Each contributes exactly one visit across the interval, including when both contribute on one lap.»[C:47] | 168 to 175 for each side; 195 to 197 for both | `gammaIndicator_of` (`TurmiteLean/Parity/Lap.lean:110`), `gammaIndicator_of_not` (`TurmiteLean/Parity/Lap.lean:113`) |
| «Thus σᵥ x = σᵤ x + increment 2, contradicting rotor equality by rotorOf_add_two and switchRotor_ne.»[C:47] | `symbol_gap_three_of_counts`, 229 to 244, applied at 260; 263 to 266 | the rotor conjunct of `blankReturnDataEq_iff` (`TurmiteLean/Parity/ReturnDataBridge.lean:64`); `rotorOf_add_two` (`TurmiteLean/Parity/Symbols.lean:54`); `switchRotor_ne` (`TurmiteLean/Parity/Symbols.lean:63`) |
| «Keep the counts in Nat until passing to the symbol increment.»[C:47] | the counts are `Nat` up to 244, where `increment_add_increment` joins the two increments | `increment` (`TurmiteLean/Parity/Symbols.lean:43`) |
| «The earlier not_changeMask_of_both establishes cancellation in the mask and by itself leaves the simultaneous-support case open.»[C:47] | not used | — |

The check found no step of the argument that needed a repair; each sentence of lines 45 and 47 is a step of the
proof as the table places it.

Two private helpers of the accepted module `TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap` are
proved again with statement and proof unchanged, because they are private there and cannot be reached from another
module: `history_label_succ`, lines 102 to 112 here, whose original `history_label_succ`
(`TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean:259`) stands at lines 259 to 269; and
`onGamma_succ_xor_succ_succ`, lines 115 to 151 here, whose original stands at lines 303 to 339 of that file. The
commission cites the second as 303–338; the helper ends at line 339, and the module's documentation names both
figures. By the session's line-by-line comparison (item C4, 2026-12-13 01:31:31 GMT) and by the subagent's
comparison by script (2026-12-13), each is identical line by line to its original, 11 and 37 lines.

The seven further private helpers, their statements copied by script:

```
private theorem gammaIndicator_profile_of_labelDifference_one (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) :
    (∀ m, m ≤ ρ → gammaIndicator (lapIter (u + m) Parity.blank) q = 0) ∧
      gammaIndicator (lapIter (u + ρ + 1) Parity.blank) q +
        gammaIndicator (lapIter (u + ρ + 2) Parity.blank) q = 1 := by
```

For each m ≤ ρ, `labelDifference_zero_on_gamma` gives δ = 0 on the origin curve of the lap u + m, so δ q = 1 keeps q
off it and its indicator is 0. `onGamma_succ_xor_succ_succ` puts q on exactly one of the origin curves of the laps r
+ 1 and r + 2, so the two indicators sum to 1, in `Nat`.

```
private theorem visitCounts_of_both_entry_sides (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (x : Cell)
    (h₁ : labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ = 1)
    (h₂ : labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ = 1) :
    (∀ m, m ≤ ρ → visitCount (lapIter (u + m) Parity.blank) x = 0) ∧
      visitCount (lapIter (u + ρ + 1) Parity.blank) x + visitCount (lapIter (u + ρ + 2) Parity.blank) x = 2 := by
```

The profile is applied to the two entry sides of x. `visitCount` is by definition the sum of their two indicators,
so the counts on the laps u to r are 0 and the counts on the laps r + 1 and r + 2 sum to 2. The sum covers the
splits 2 + 0, 1 + 1 and 0 + 2: the case in which both entry sides are carried on the same lap is the split 2 + 0 or
0 + 2, so the clause «including when both contribute on one lap»[C:47] needs no case of its own.

```
private theorem symbol_succ (m : Nat) (x : Cell) :
    lapIter (m + 1) Parity.blank x =
      lapIter m Parity.blank x + increment (visitCount (lapIter m Parity.blank) x) :=
```

`lapIter_succ'` and the definition of `lapSymbols` at the variable index m.

```
private theorem symbol_const_of_zero_visits (i n : Nat) (x : Cell)
    (hz : ∀ m, m < n → visitCount (lapIter (i + m) Parity.blank) x = 0) :
    lapIter (i + n) Parity.blank x = lapIter i Parity.blank x := by
```

The same lemma as in `LastVisit.lean`, proved again in this module because each module is a separate import root.

```
private theorem symbol_add_assoc_table (a b c : Symbol) : a + b + c = a + (b + c) := by
```

A table over `Symbol`, closed by `decide`.

```
private theorem increment_add_increment (a b : Nat) : increment a + increment b = increment (a + b) := by
```

Arithmetic modulo 4 on the values of two natural numbers, closed by `omega`.

```
private theorem symbol_gap_three_of_counts (u ρ : Nat) (x : Cell)
    (hz : ∀ m, m ≤ ρ → visitCount (lapIter (u + m) Parity.blank) x = 0)
    (hsum : visitCount (lapIter (u + ρ + 1) Parity.blank) x +
      visitCount (lapIter (u + ρ + 2) Parity.blank) x = 2) :
    lapIter (u + ρ + 3) Parity.blank x = lapIter u Parity.blank x + increment 2 := by
```

The laps u to r keep the symbol of x; the laps r + 1 and r + 2 add the increments of their visit counts; the symbol
table and `increment_add_increment` join the two increments into the increment of the sum, which `hsum` makes 2. The
counts stay in `Nat` until that rewrite at line 244.

The names checked in the source on 2026-12-13: `returnMask` and `not_changeMask_of_both` occur in `SupportArcs.lean`
only in its documentation, lines 30, 31 and 62, and the binder `_huv` only at line 252 and in the documentation at
line 34; the proof, lines 256 to 266, uses none of them.

## 6. Three wordings of the paper audit superseded, and what stays open

The audit is `docs/m2_p3_north_edge_history_forcing_audit.md` at the baseline: the file equals its blob at
`a3d09ee7` (`git hash-object` against `git rev-parse` of that blob, both `bb04123212727a5d1958cc41dcb0bb6547a3519e`,
the subagent's check of 2026-12-13 02:19:46 GMT), and so does its instruction record
`docs/m2_p3_north_edge_history_forcing_instruction_verbatim.md` (both `46b36b867d9dd078f863365609e577d5784732a3`).
Neither file is changed by this milestone. Where the audit and this section differ, this section holds.

> «Supersede the following three wordings in the new report, leaving the audit and its instruction record byte-for-byte intact.»[C:62] «Cite the relevant sources.»[C:62]

The notation of this section is the audit's: A is its set of the laps before u that carry qN, r = u + ρ, and y is a
first-contact witness.

### 6.1 Line 68: when an earlier carrying lap exists

(a) Superseded: «Under P3, A has an odd number of elements, and an earlier carrying lap exists exactly when it has
at least three, which nothing read decides.»[M2:docs/m2_p3_north_edge_history_forcing_audit.md:68]

(b) The commission's wording: «Under odd north-edge history, the set A of earlier laps carrying qN is
nonempty.»[C:64] «A carrying lap strictly before max A exists exactly when |A| ≥ 3, since |A| is odd.»[C:64] «When
|A| = 1, its sole element already supplies a carrying lap before u.»[C:64]

(c) Why. The label of a half-edge at a return is the parity of a counter of the actual walk: `historyParity`
(`TurmiteLean/Parity/DecisionDomains.lean:269`). It is 0 at the start, `historyParity_zero_at_start`
(`TurmiteLean/Parity/AxisZero.lean:67`), and each lap adds the origin-curve indicator of the lapped field as a
parity, `gammaParity` (`TurmiteLean/Parity/Lap.lean:63`): this is the update law `stageCertificate_succ_τ`
(`TurmiteLean/Parity/ContactParity.lean:126`) with `stageCertificate_eq_history`
(`TurmiteLean/Parity/History.lean:109`), stated as the private `history_label_succ`
(`TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean:259`) and proved again in `SupportArcs.lean`,
and summed over laps that do not carry the half-edge in `historyParity_blank_const_off_gamma`
(`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:69`). Summed over the laps before u, in words and on paper,
the label of qN at u is the parity of the number of elements of A; that sum is paper reasoning here, not a cited
declaration. An odd label therefore gives |A| odd, hence nonempty; with |A| odd, a carrying lap before max A exists
exactly when |A| ≥ 3; and when |A| = 1 its one element is itself a carrying lap before u. The old sentence left open
what an earlier carrying lap is earlier than: read as earlier than u, its equivalence with at least three elements
fails at |A| = 1, where the one element is such a lap; read as earlier than max A, it is the commission's second
sentence.

(d) Not changed: the audit's case (Z2) at its line 67, that an odd greatest element of A has an earlier, even
carrying lap, which uses earlier in the second sense; and its parity results (T0) to (T3) and items (4) to (6) of
its section 3, which precede the superseded sentence and do not refer to it.

### 6.2 Line 86: no derivation found is not independence

(a) Superseded: «No conjunct forces them:»[M2:docs/m2_p3_north_edge_history_forcing_audit.md:86] and «No further
constraint forcing the count was found.»[M2:docs/m2_p3_north_edge_history_forcing_audit.md:86]

(b) The commission's wording: «“No derivation from the conjuncts examined here forces the parity of the column
count.”»[C:65] «The audit leaves logical independence unproved.»[C:65]

(c) Why. The audit examined named conjuncts, the visited set, the rotor field, the stored record and one constraint
modulo four, and found no derivation of the column parities among them: that is a statement about what was examined.
The words «No conjunct forces them»[M2:docs/m2_p3_north_edge_history_forcing_audit.md:86] read as a statement that
no derivation exists, which the audit does not prove. Whether the conjuncts force those parities or leave them free
is not established, there or here; this milestone proves nothing about the column count.

(d) Not changed: the audit's reading of each conjunct on that line, and its conclusion that the modulo-four identity
selects no branch.

### 6.3 Line 102: first carried is relative to u

(a) Superseded: «Both sides of that arc are first carried by the lap r +
1»[M2:docs/m2_p3_north_edge_history_forcing_audit.md:102]

(b) The commission's wording: «The two sides of the support arc of a first-contact witness y are first carried on or
after u by lap r + 1.»[C:66] «Their label 1 at u already entails earlier carriage before u.»[C:66]

(c) Why. `labelDifference_zero_on_gamma` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:93`) gives δ = 0 on
the origin curves of the laps u to r, so a half-edge with δ = 1 is not carried on those laps; the audit's derivation
on that line places the first carriage on or after u at the lap r + 1. Before u the case is different: if no lap
before u carried a half-edge, `historyParity_blank_const_off_gamma` at i = 0 and n = u with
`historyParity_zero_at_start` would make its label 0 at u. So label 1 at u entails carriage on some lap before u.
The same line of the audit gives that label: «At every tuple with (H) the arc of y off Γᵣ carries δ = 1 and label 1
at u»[M2:docs/m2_p3_north_edge_history_forcing_audit.md:102]. Read without the words «on or after u»[C:66], the old
clause would contradict it.

(d) Not changed: the counts on the laps r, r + 1 and r + 2 that the audit derives for y on that line, and the
exchange at r.

### 6.4 What the results leave open

> «Explain exactly what the results leave open.»[C:68] «At each shortest-gap tuple the remaining P3 question is whether admissibility forces k even.»[C:68] «Neither the parity formula nor the support exclusion alone settles P3.»[C:68] «Leave the full visit-count classification, longer-gap forcing, general column-count formalisation, base-anchor and terminal reachability audits for later.»[C:68] «Make no existence claim about admissible pairs.»[C:68]

A gives, at every pair with F1's hypotheses, a lap k < u that is the last one before u to visit c, with the label of
qN at u equal to `natParity (k + 1)`; C gives the same label at every side of c for every such k. With F2,
kernel-checked at the baseline, the visit of F2 holds if and only if k is even: this is a Lean example of the two
conformance files, not a theorem of the library. P3, odd north-edge history at every shortest-gap tuple, is
therefore the statement that k is even at every such tuple, as the audit already reads it: «It asserts the last
visiting lap rather than assuming it, because F1's hypotheses supply that lap (c ∈ Vᵤ); with F2 it then makes P3 the
statement that this k is even.»[M2:docs/m2_p3_north_edge_history_forcing_audit.md:139] Nothing here proves or
refutes it. D excludes a cell with both entry sides supporting, and so makes the mask equivalence of the
commission's line 58 hold, as an example; D says nothing about the parity of k.

Not claimed here: which parity k has at any pair; whether the visit holds or fails at any pair; anything at a gap
other than v = u + ρ + 3 for D or for the criterion example; a visit-count classification; a column count; a base
anchor; anything on the terminal question; and that a pair satisfying the hypotheses exists.

## 7. Verification

### 7.1 Builds

> «Build each new module explicitly and run the repository build serially on the M2.»[C:72]

The subagent's builds and compiles of the two modules and the repository builds, each alone, from its clock and
build logs (2026-12-13 GMT):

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
| 2 | `lake env lean` on `SupportArcs.lean` | by 00:54:28 | exit 0, output byte-identical to the first |
| 3 | the new driver's run of record: `lake build` of both modules, then `lake env lean` on each | 01:49:48–01:50:09 | exit 0; 192 jobs, both modules `Replayed`; the two compiles at output lines 218 and 222 |
| 3 | `lake build`, of record | 01:50:46–01:50:47 | exit 0; `Build completed successfully (35 jobs).` only |

No line of these build and compile outputs holds a warning or an error (the subagent's count). In scratch, before
placement, one development compile of A's module failed and two printed a warning, a deprecation and an unused
variable, each removed before placement (section 9). The repository's build reaches neither new module, since the
root module imports no Highways module (section 3), so each module was built by name; in the run of record the
driver's own `lake build` found both up to date and replayed them, and its `lake env lean` calls compiled each
module file afresh, with the axiom lines of the four theorems. The machine was shared with another party's builds
during the round (item A6), so durations say nothing about the proofs.

### 7.2 The statements against the contracts

| check | by | result |
|---|---|---|
| the six propositions fixed before the first brief (A to D and the two contract propositions) | the session (item B1) | `targets_fixed.lean`, 123 lines, sha256 `128352ce9669083c6077b7f12b2ad6e177d4775ca0633d6d92c3279d4fba605e`, elaborated against the baseline library on 2026-12-12 at 23:55:54 GMT, exit 0; nothing proved or defined there |
| the session's conformance file against the modules, on the first and on the final bytes | the session (item C1) | exit 0 both times, identical outputs, 13 examples |
| the printed types against the printed targets | the session (item C2) | 4 of 4 equal after the stated normalisation |
| A's statement against the audit's lines 124 to 137 | the subagent | equal character for character (2026-12-13 00:41:00 GMT) |
| the subagent's conformance file | the subagent | exit 0 (2026-12-13 00:35:19 GMT), 23 examples, the same output after the refactor and after the documentation correction |
| the signatures captured by the driver against `scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt` | the driver's rule W11 | byte for byte, in both development runs and in the run of record; Lean printed that file for the subagent on 2026-12-13 at 01:01:16 GMT |

### 7.3 The focused driver

> «Provide fresh focused verification material following the accepted north-edge milestone, including its archive guard, source scan, exact-signature and audit checks, and targeted controls.»[C:72] «Inventory every new proof-module constant, including private and generated declarations, by exact kernel identity, kind and defining module.»[C:72] «Compare against an independent inventory of the compiled environment.»[C:72]

The driver is five files in `scripts/plateau_last_visit_support_arcs/`:

| file | role |
|---|---|
| `KernelAudit.lean` | lists every constant defined under `TurmiteLean.Highways.PlateauLastVisitSupportArcs`, with kernel identity, kind and axioms |
| `TheoremStatements.lean` | prints the four signatures with proof terms |
| `check_outputs.py` | scans the sources and checks the outputs, rules W1 to W11 |
| `expected_theorem_statements.txt` | Lean's own print of the four signatures, W11's reference |
| `verify_plateau_last_visit_support_arcs.sh` | runs them into a fresh destination behind the model's destination guard |

The subagent's `make_driver.py` made the four program files from those of `scripts/plateau_north_edge_history/` by
30 exact replacements, each with an asserted count, applied 97 times in all (2026-12-13, clock entry 01:00:28 GMT):
the module path, the tag and the hyphenated tag (class a, 79 applications); the module names in the import lines, in
the build command and in the line counting declarations by module (class b, 4); the count words, the target names
and the target tuple (class c, 10); the line naming the model of the audit helpers and the shell driver's header
(class d, 2); and the description comment and the added `#check` lines of `TheoremStatements.lean` (class e, 2). The
fifth file is Lean's output for the new `TheoremStatements.lean` (2026-12-13 01:01:15 to 01:01:16 GMT), copied once.
By the session's comparison against the model after undoing the renames, the hunks that remain are the count words,
the target names, the description sentences, the added `#check` lines, the header, the line naming the model of the
helpers and the new expected statements (item C5).

The descriptive comment in the shell driver's header and in line 4 of `TheoremStatements.lean` was replaced after
Phase 2. The wording that the Phase 2 brief prescribed was wrong about D (the session's failure 19); the session's
first two corrected wordings were stopped by the subagent's adversarial readings before any edit (its failures 21
and 22); its third corrected wording was applied in Phase 2d (2026-12-13 01:24:15 GMT), by a script that asserted
the old bytes. Only those comment lines changed: the shell driver's lines 2 to 10 became 13 lines, and line 4 of the
Lean file was replaced. On the final bytes ran the subagent's development run 2 (01:24:51 to 01:25:10 GMT), its two
shell controls (01:25:34 to 01:25:36 GMT) and the run of record.

The run of record (2026-12-13 01:49:48 to 01:50:09 GMT) exited 0 with the last line
`verify_plateau_last_visit_support_arcs: PASS`, and its five outputs equal those of development run 2 byte for byte.
Its inventory is 33 theorems: 4 public, 15 declared private helpers and 14 auxiliaries generated under private
names; 15 in `LastVisit` (3 public, 6 declared private, 6 generated) and 18 in `SupportArcs` (1, 9 and 8); no public
generated constant. By script from the run of record's declarations table and axiom audit:

| # | kind | module | name | dependencies |
|---:|---|---|---|---|
| 0 | thm | SupportArcs | `TurmiteLean.Highways.PlateauLastVisitSupportArcs.not_both_entry_sides_support_of_gap_three` | propext, Classical.choice, Quot.sound |
| 1 | thm | LastVisit | `TurmiteLean.Highways.PlateauLastVisitSupportArcs.topRight_cell_last_pass_exchanged` | propext, Classical.choice, Quot.sound |
| 2 | thm | LastVisit | `TurmiteLean.Highways.PlateauLastVisitSupportArcs.topRight_cell_north_history_eq_natParity_last_pass` | propext, Classical.choice, Quot.sound |
| 3 | thm | LastVisit | `TurmiteLean.Highways.PlateauLastVisitSupportArcs.topRight_cell_side_history_eq_natParity_last_pass` | propext, Classical.choice, Quot.sound |
| 4 | thm | LastVisit | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.exchanged_of_visit_even_after` | propext, Classical.choice, Quot.sound |
| 5 | thm | LastVisit | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.exchanged_of_visit_even_after._proof_1_1` | propext, Classical.choice, Quot.sound |
| 6 | thm | LastVisit | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.exists_last_visiting_lap` | propext, Classical.choice, Quot.sound |
| 7 | thm | LastVisit | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.exists_last_visiting_lap._proof_1_1` | propext, Classical.choice, Quot.sound |
| 8 | thm | LastVisit | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.footprint_cell_visited_at_u` | propext, Classical.choice, Quot.sound |
| 9 | thm | LastVisit | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.footprint_cell_visited_at_u._proof_1_1` | propext, Classical.choice, Quot.sound |
| 10 | thm | LastVisit | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.last_interval_zero_visits` | propext, Classical.choice, Quot.sound |
| 11 | thm | LastVisit | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.last_interval_zero_visits._proof_1_1` | propext, Quot.sound |
| 12 | thm | LastVisit | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.last_interval_zero_visits._proof_1_2` | propext, Quot.sound |
| 13 | thm | LastVisit | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.last_interval_zero_visits._proof_1_3` | propext, Quot.sound |
| 14 | thm | LastVisit | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.parity_eq_one_of_add_one_eq_zero` | propext |
| 15 | thm | LastVisit | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.symbol_const_of_zero_visits` | propext, Classical.choice, Quot.sound |
| 16 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.gammaIndicator_profile_of_labelDifference_one` | propext, Classical.choice, Quot.sound |
| 17 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.gammaIndicator_profile_of_labelDifference_one._proof_1_1` | propext, Classical.choice, Quot.sound |
| 18 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.gammaIndicator_profile_of_labelDifference_one._proof_1_2` | propext, Classical.choice, Quot.sound |
| 19 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.history_label_succ` | propext, Classical.choice, Quot.sound |
| 20 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.increment_add_increment` | propext, Quot.sound |
| 21 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.increment_add_increment._proof_1_1` | propext, Quot.sound |
| 22 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.onGamma_succ_xor_succ_succ` | propext, Classical.choice, Quot.sound |
| 23 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.onGamma_succ_xor_succ_succ._proof_1_1` | propext, Quot.sound |
| 24 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.symbol_add_assoc_table` | (none) |
| 25 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.symbol_const_of_zero_visits` | propext, Classical.choice, Quot.sound |
| 26 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.symbol_gap_three_of_counts` | propext, Classical.choice, Quot.sound |
| 27 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.symbol_gap_three_of_counts._proof_1_1` | propext, Classical.choice, Quot.sound |
| 28 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.symbol_gap_three_of_counts._proof_1_2` | propext, Classical.choice, Quot.sound |
| 29 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.symbol_succ` | propext, Classical.choice, Quot.sound |
| 30 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.visitCounts_of_both_entry_sides` | propext, Classical.choice, Quot.sound |
| 31 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.visitCounts_of_both_entry_sides._proof_1_1` | propext, Classical.choice, Quot.sound |
| 32 | thm | SupportArcs | `_private.TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs.0.TurmiteLean.Highways.PlateauLastVisitSupportArcs.visitCounts_of_both_entry_sides._proof_1_2` | propext, Classical.choice, Quot.sound |

The kernel identities are in `focused/plateau_last_visit_support_arcs_kernel_identities.txt`. Every dependency is
propext, Classical.choice or Quot.sound: 25 rows list all three, 6 list propext and Quot.sound, 1 lists propext
alone, and 1, the `Symbol` table, depends on no axiom. The session's inventory and the subagent's agree on all 33
names, kinds, defining modules and private flags, and the rows of the driver's table on all 33 (item C3, item F1).

> «Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts.»[C:72]

The scan refuses in a module the words sorry, admit, axiom, native_decide, unsafe and implemented_by, «nor any of
#eval, #reduce, #compile, run_cmd, run_elab, run_meta, builtin_initialize and set_option (plain
substrings)»[M2:scripts/plateau_last_visit_support_arcs/check_outputs.py:10-11], and, in the code outside comments
and strings, declaration and command words, attributes and public theorems other than the four targets. The two
modules and the two Lean driver files pass it in the run of record (output line 223). The subagent's controls
(`subagent/controls/results.txt`), 56 invocations in Phase 2 (2026-12-13 01:05:15 to 01:06:11 GMT) and 2 in Phase
2d:

| invocations | required | result |
|---|---|---|
| 38 runs of the checker on altered copies of the development run's outputs | C1, the genuine copy, exit 0; the others exit 1 with the rule their control names, except C23, a control added by the subagent whose outcome was to be reported | C1 exit 0; 36 exit 1 as expected; C23 exit 0 (the limit below) |
| 16 runs of the source scan | C13 and C14g exit 0; nine exit 1; C17scan (a target made private, four runs) and C18 (a target's name declared in the other module) allowed either way | as expected; the five rows allowed either way pass the scan, and with one target's signature block absent or its record under a private name the checker refuses by W10 (C17sig) or W4 (C17inv) |
| 2 runs of the shell driver into a refused destination, and the same 2 in Phase 2d | exit 2, classes `exists` and `marker` | as expected; the listings before and after identical |

By the session's reading of the results file, 45 rows have the exit status and rule that its brief fixed, none
differs, 5 were allowed either way and 6 were added by the subagent (items E1 and E2). The 54 rows that exercise
`check_outputs.py` on prepared inputs were not rerun after Phase 2d, since neither that program, nor
`KernelAudit.lean`, nor the expected statements changed (a decision of the session, item E3). The limit that the
added control C23 shows: the checker's rule W9 accepts a public generated constant under a target, as the accepted
model's rule does. The two modules have no such constant (item C3). This is a limit of the driver, not a defect
found in the modules.

### 7.4 The exporter and nanoda check

> «Export the complete dependency closure from an isolated snapshot of the final sources, match the export to the compiled declarations and run pinned nanoda allowing only propext, Classical.choice and Quot.sound.»[C:72] «Include valid, ill-typed and forbidden-axiom fixtures and a rejected proof-body mutation for each public target.»[C:72] «Preserve commands, statuses, hashes and a complete evidence manifest.»[C:72]

The session ran this check, by its figures (items D1 to D7):

| step | result |
|---|---|
| the chain of eight steps, one process at a time under `nice -n 19`, in a workspace outside the repository | run twice: a development run on the bytes of the subagent's first hand-back (2026-12-13 00:45:17 to 00:50:06 GMT) and THE RUN OF RECORD on the final bytes (2026-12-13 01:10:39 to 01:15:29 GMT); the two exports have the same sha256; each run lay between a hand-back of the subagent and the session's next message, an interval in which the subagent takes no step |
| the isolated snapshot | 191 source files, the two new modules and their import closure inside `TurmiteLean`, 191 modules compiled afresh; 191 of 191 equal the worktree's files, 189 tracked at `a3d09ee7` and equal to their blobs, 2 the new modules; the closed `TurmiteLean.Parity.ReplayTraversal` compiled as a dependency, its content displayed nowhere |
| the export | 27,346,880 bytes, 498,780 lines, sha256 `60d4d96b80aa92391effd97d3a982a8d8e2ce320f40faee4ee84501865d50858`, not committed |
| nanoda, allowing only propext, Classical.choice and Quot.sound | `Checked 3638 declarations with no errors`, exit 0, 0 bytes on standard error |
| the read-back by the reviewed comparator | 3,638 declaration records matched to the pinned import environment |
| what was checked | the complete dependency closure of the 33 constants of the two modules, all safe theorems, 29 with private names; axioms in the export Classical.choice, Quot.sound and propext and no other; 0 declarations outside the closure, 0 missing dependencies |
| the closures of the public theorems | A 3,619 declarations (15 new constants, 1,170 other constants of the project); B 3,593 (9, 1,151); C 3,601 (10, 1,158); D 3,342 (18, 1,014) |
| the fixtures, same binary and policy | valid: exit 0; ill-typed: exit 101; forbidden axiom: exit 1 |
| one proof-body mutation per public target, its body replaced by its own statement | rejected with exit 101 each, at export lines 498,780 (A), 494,130 (B), 498,552 (C) and 264,607 (D); the unmutated export's sha256 unchanged after each |
| the tools | lean4export, nanoda and lean each with the sha256 of the reviewed audit's committed manifest in `docs/m6_nanoda_audit_record_evidence/`, before and after the run |

Its standing, as item D states it: run by the session, which also fixed the statements and directed the work; nanoda
is a checker independent of Lean's kernel in implementation, fed by a separate exporter; the check is not
independent of the session, of Lean's elaborator or of the exporter, and covers the constants of the two new modules
and their dependency closure and nothing else. It is not a third party's check. Not checked by it: nothing outside
that closure, no executable behaviour, the conformance examples, and whether any pair with the theorems' hypotheses
exists (item D7). Of the inventories: the subagent's three, by its own Lean command over the environment compiled in
the worktree (2026-12-13 00:35:55, 00:38:19 and 00:54:42 GMT), and the session's, from the fresh objects of its
isolated snapshot, were obtained from different builds; both rest on Lean's elaborator. The subagent's first two
preceded the session's first chain; the first counted 35 constants, six of them public generated auxiliaries of B
and C, and led to the refactor of section 4.

### 7.5 The eight inherited drivers

> «Run the eight inherited drivers serially in separate fresh destinations outside every archive. For scripts/verify_parity.sh use a fresh ordinary directory under docs/ in a disposable checkout with a destination name that does not end in _evidence. Give the seven focused drivers distinct fresh scratch destinations. Compare all 49 standard outputs byte-for-byte against the blobs at a3d09ee7 under docs/m2_north_edge_history_shortest_gap_evidence/ before copying results into the new evidence:»[C:74]

```
  verify_parity                      archive root, 14 standard outputs excluding verify_parity_output.txt
  plateau_slide_failure              focused_f2_f3/, 5
  plateau_top_right_cell             focused_top_right_cell/, 5
  plateau_lower_row_separation       focused_lower_row_separation/, 5
  plateau_south_support_side         focused_south_support_side/, 5
  plateau_first_contact_visit_count  focused_first_contact_visit_count/, 5
  plateau_all_gap_sharing            focused_all_gap_sharing/, 5
  plateau_north_edge_history         focused/, 5
```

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
`docs/m2_last_visit_support_arcs_parity_outputs` relative to the checkout; runs 2 to 8 from the repository with
repository-relative script paths and fresh scratch destinations; each start lies after the end before it (item F1).
No output line holds a warning or an error. By the subagent's comparisons (2026-12-13 01:43:37 to 01:49:33 GMT) and
the session's (2026-12-13 01:57:03 GMT, item F1), the 49 standard outputs are byte-identical to their blobs at
`a3d09ee7` and to the working-tree files under `docs/m2_north_edge_history_shortest_gap_evidence/`, at its root and
in `focused_f2_f3/`, `focused_top_right_cell/`, `focused_lower_row_separation/`, `focused_south_support_side/`,
`focused_first_contact_visit_count/`, `focused_all_gap_sharing/` and `focused/`. Run 1's captured output is not
identical to that folder's `verify_parity_output.txt`, which the commission leaves out of the fourteen: only Lake's
progress lines differ (the subagent's comparison at 01:43:37 GMT, the session's at 01:58:38 GMT, item F2). Run 1 has
1,267 lines against 1,182; each has 1,150 other lines, equal as multisets, of which 18 stand at another position,
the messages Lake prints under the progress lines of three modules; this run has 93 `Built` lines, 84 under
`TurmiteLean.Parity.` and 9 under `TurmiteLean.Highways.`, and 24 `Replayed`, the previous one 32 `Replayed` and no
`Built`. Lake compiled modules in runs 1, 2 (6 modules) and 7 (1 module) and none in the other runs, by the
subagent's count; the verifier's own `lake env lean` calls printed 258 `Compiled` lines in run 1.

The disposable checkout, made by the session's script outside the repository on 2026-12-13 from 01:27:45 to 01:27:58
GMT after the eight new files were frozen (item F3), is a local clone of the worktree's one branch at `a3d09ee7`,
made by git's own transport between two local directories, with byte copies of the eight new files and a copy of the
worktree's `.lake/build`: the session's design for the commission's «For scripts/verify_parity.sh use a fresh
ordinary directory under docs/ in a disposable checkout with a destination name that does not end in
_evidence.»[C:74] It holds no untracked file of the original checkout, and the destination did not exist in it
before run 1 (also by the subagent's check, 2026-12-13 01:31:09 GMT). By modification times (item F3), run 1 wrote
there its fourteen outputs, the six tracked `scripts/*/TheoremStatements.lean` rewritten with unchanged content, and
files under `.lake`; in the worktree no file outside `.git` and `.lake` changed during Phase 3. The comparisons came
before any copy was staged; the outputs stand in the evidence folder as byte copies, each with its digest in the
manifest. The new theorems' own evidence, `focused/` with `focused_run/` and the session's `nanoda/`, stands apart
from the eight inherited runs.

## 8. Preservation

The session took the worktree's baseline lists on 2026-12-12 from 23:54:30 to 23:54:50 GMT, before any new file
existed: the 12,380 tracked files with their sha256, and the 117 earlier archive directories under `docs/` with
their 11,617 files (item G). The commission:

> «Make one additions-only local commit on the new branch, limited to the new proof modules, focused verification material, one report and this commission verbatim.»[C:91] «Preserve all 12,380 inherited paths including 838 Lean files, frozen M6, 1,321 docs/m6_* paths and 11,617 files in 117 prior archive directories.»[C:91] «Add nothing inside any prior archive.»[C:91]

The subagent's `shasum -a 256 -c` runs over the tracked list, inside its state checks of 2026-12-13 from 00:39:25 to
00:39:32, 01:06:33 to 01:06:40, 01:25:54 to 01:26:01 and 01:51:10 to 01:51:16 GMT, each printed 12,380 lines ending
in `: OK` and no other line, and each state check found the new entries only, nothing staged and `git diff --stat`
empty. The session's re-hash of all 12,380 tracked files after Phase 3 (2026-12-13 01:59:38 to 01:59:43 GMT) found
every one unchanged, and its status check at 01:57:33 GMT showed HEAD `a3d09ee7` on the new branch, the three new
entries, nothing staged, no tracked file modified and, with ignored entries shown, only `.lake/` (item G). So no
inherited path had changed and no file had been added inside an earlier archive at that time.

The original checkout: the subagent's logs record no read, listing, hash or entry of it, and its self-checks of
Phases 1 and 2 state that it read, listed and searched nothing there; the session's audits of its record for Phases
2b to 3 found no call naming it. The commission: «Leave the original checkout, branch selection, index and build
products alone.»[C:5] «Report only the count and digest for that baseline.»[C:89] «Report extras by aggregate count
only.»[C:89] The session's read-only checks of it, on 2026-12-12 at 23:51:05 GMT and on 2026-12-13 at 01:59:52 GMT
(item G2): HEAD `a3d09ee7` on its own branch, nothing staged and no tracked file modified both times; the private
baseline 1,514 files with the listed content, its list's sha256
`e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c`; additional untracked files by aggregate count
only, 151 at the first check and 450 at the second. New in this milestone: the record, the two modules, the five
driver files, the evidence folder and this report.

> «Verify the sole parent and compare full trees by path, mode and blob.»[C:91]

That comparison can only follow the commit: it is the session's check after the commit, reported to the author, and
this report cannot contain it. The last recheck of the private baseline before the commit is recorded in the
evidence folder (`orchestrator_checks/`), not here.

## 9. Limits, failures and unverified claims

(a) The commission's obligations, and what meets them:

| the commission | obligation | met by |
|---|---|---|
| opening | read `AGENTS.md`; verify the commits, the tracked worktree and index, the toolchain pin and the private baseline | the session (items A2 to A4); the subagent read `AGENTS.md` and checked HEAD, parent, branch and Lean's version in its Phase 1 |
| opening | a fresh local proof branch in an isolated linked worktree; the original checkout left alone; only tracked baseline sources and the new files | the session's one command (item A5); section 2 |
| section 1 | A, B and C with descriptive names in fresh sibling modules, checked against the audit's sections 3 and 6 | sections 3 and 4 |
| section 2 | D, checking the commission's argument | sections 3 and 5 |
| section 3 | independent examples, the exact four types, the two contract propositions, captured signatures; examples kept apart from declarations | section 3.1 and the two conformance files |
| section 3 | supersede three wordings with citations, the audit and its record intact; what stays open; no existence claim | section 6 |
| section 4 | explicit builds and the repository build; focused material with guard, scan, signature and audit checks and controls; inventory and an independent one; export and nanoda with fixtures and mutations; commands, statuses, hashes and a manifest; the exclusions; the eight inherited drivers and the 49 comparisons; the original checkout's baseline | section 7; section 8; the evidence folder |
| section 4 | one additions-only local commit, sole parent and full-tree comparison, preservation, hand-back | section 8 up to this text; the commit, the comparison and the hand-back lie outside it |
| last paragraph | no stage evaluation; no empirical run, replay, simulation, Golly, M5 work or Addendum 4; Turmites and vant-hunts read-only; stop at the local commit; no push, tag or amend | (f) below; the subagent's logs record none of the excluded kinds |

Met in another form than the commission's words:

| the commission's words | the form |
|---|---|
| a fresh local proof branch in an isolated linked worktree | the branch ref and the worktree registration that creating the linked worktree added to the repository's shared git directory (item A5) |
| «Provide fresh focused verification material following the accepted north-edge milestone, including its archive guard, source scan, exact-signature and audit checks, and targeted controls.»[C:72] | a focused driver directory under `scripts/` counted among that material |
| «For scripts/verify_parity.sh use a fresh ordinary directory under docs/ in a disposable checkout with a destination name that does not end in _evidence.»[C:74] | a local clone of the worktree with the new files copied in and a copied build directory (item F3) |
| the three clauses of Last(k), written out in the contracts | one hypothesis `hk` in B and C (item B2) |
| u < v in D | the binder `_huv` (item B4) |
| «Derive any required helper in the new module using accessible declarations.»[C:45] | also two private helpers of an accepted module proved again in `SupportArcs.lean` (section 5) |
| the nanoda check | its chain run twice (item D1) |
| «Supersede the following three wordings in the new report, leaving the audit and its instruction record byte-for-byte intact.»[C:62] | text with citations (section 6) |
| the two contract propositions | Lean examples, not declarations (section 3.1) |

(b) What the driver does not establish. It audits only the 33 constants of the two new modules, and its traversal
and its checker rest on one environment under one toolchain, so they are not independent of each other. The scan is
lexical: it passes a module whose target is made private (C17scan; the checker's W4 then refuses the transcript) or
that declares a target's name in the other module (C18). W9 accepts a public generated constant under a target
(C23). W11 compares with a file that Lean printed in this milestone, not with the commission's text, which sections
3 and 7.2 check otherwise. The driver does not pin the bytes of the module files. And «nothing but that exclusive
mkdir protects against»[M2:scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh:84] a
change of the file system between the guard's lookups and that `mkdir`.

(c) The nanoda check is the session's: independent of Lean's kernel in implementation, not of the session, and not
of Lean's elaborator and exporter (section 7.4).

(d) Failures and breaches, by party. The subagent, by its logs: 5 messages with more than one tool call, two Read
calls and two Edit calls in Phase 1, two Read calls twice in Phase 3, and two Edit calls on a scratch draft of this
text in Phase 4 (logged 2026-12-13 02:36:09 GMT), each logged when it happened; none in Phases 2 to 2d. No Bash
command with a second `cd`; two commands hold the letters cd only as text, in a log line and a search pattern (Phase
3). Commands naming a repository path in relative form: in their operations, only the nine forms that the Phase 3
brief prescribes (run 1's destination, the script paths of runs 2 to 9); in the log text they append, nine commands
with a bare file name or a relative path, one in Phase 1 (2026-12-13 00:23:06 GMT, found by the session), five in
Phase 2, one in Phase 2d and two in Phase 3. In Phase 1 two of its scripts read the audit file to compare A's
signature, which the subagent logged as a possible breach of its rule on what its scripts read. Failed commands: one
development compile of A's module (exit 1, 2026-12-13 00:16:51 GMT); the first conformance run (exit 1, 00:34:53
GMT); two commands whose status was 1 only because a closing `grep -c` counted zero (Phase 1, from 00:38:33 GMT;
Phase 2, 01:01:16 GMT); one diff command of Phase 2 that failed in substance (zsh did not split its loop variable;
01:00:37 GMT); and the reruns its rules count, after the refactor of Phase 1 and after the documentation correction
of Phase 2. One figure of its Phase 1 log was wrong: it gave its conformance file 384 lines, where a count of
2026-12-13 02:28:31 GMT gives 383. Compaction of its context, by its own notes: at the start of Phase 2 the harness
showed a note that instruction files were re-read after the conversation was compacted (logged 2026-12-13 00:53:02
GMT); and during run 1 of Phase 3, between 01:31:56 and 01:40:39 GMT, which it did not recognise at once and logged
at 01:43:37 GMT, after the run, re-reading its rules and the brief before its next command.

The session, from its copy of the subagent's record (item H, copied 2026-12-13 01:56:23 GMT): 565 tool calls and 6
hand-back calls; 110 Bash calls, none without the leading `cd`, none with a second `cd`, no git mutation, no network
command; 31 calls that start Lake, Lean, the verifier or a focused driver, with 39 starts, all under `nice -n 19`,
none before the end of the one before it; 4 messages with more than one tool call; 160 error-flagged results, 2
before Phase 3 (at 00:38:33 and 01:01:16 GMT) and 158 in Phase 3, 157 of them Read calls of an exit file that did
not yet exist and one refused Edit; and 1 compaction mark, stamped 2026-12-13T01:37:21.265Z, during run 1, and none
in Phases 1 to 2d. The session's audit of Phase 3 flags 9 commands naming a repository path in relative form, the
nine prescribed ones, and not the log texts that the subagent counts. Where the two accounts differ, both stand as
given: before Phase 3 the subagent lists the failed commands above and the session counts 2 error-flagged results;
and the subagent noted a compaction at the start of Phase 2, where the session's copy holds no mark. The session's
own context was compacted 5 times after the commission arrived (item H). The session's own failures are listed in
`process/my_failures.txt` of the evidence folder, 25 items.

(e) What nobody verified. No party re-checked the proofs of inherited theorems by reading them: the subagent read
inherited sources, some with their proofs, to write its own proofs, not to check theirs; they are kernel-checked
through the builds and re-checked by nanoda as dependencies. The independent review's own text beyond what the
commission says of it: the subagent has not seen it, and item A1 states what the session received (section 2). The
paper audit's deductions beyond those that the four theorems formalise and beyond the three wordings of section 6,
among them the half-edge argument of its item (4) (section 4). Executable behaviour.

(f) No stage evaluation.

> «No stage evaluation anywhere, including scratch, #eval or #reduce.»[C:93]

The subagent's scans of the two modules (2026-12-13, Phase 1 and after the documentation correction, and the
driver's scan in each run) passed a token list that includes `#eval` and `#reduce`, and found as tactic words in the
code only `omega`, on indices, times and counts, and `decide`, on the tables over `Parity`, `Fin 2`, `Symbol` and
`Fin 4`. Its 14 scratch Lean files hold no `#eval` or `#reduce` line (its count, 2026-12-13 02:28:31 GMT), and its
inventory file reads the environment with one `run_cmd`, as `KernelAudit.lean` does. By the session's figures, its
fixed-targets file proves, defines and evaluates nothing (item B1), and no stage, lap, walk or footprint is computed
anywhere in its nanoda chain (item D7).

## 10. Evidence map

- `docs/m2_last_visit_support_arcs_instruction_verbatim.md`: the commission.
- `TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean` and
  `TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean`: the modules.
- `scripts/plateau_last_visit_support_arcs/`: the focused driver.
- `docs/m2_last_visit_support_arcs_evidence/`: the verifier's outputs at its root, with `verify_parity_output.txt`
  and `parity_run/`; `focused_f2_f3/`, `focused_top_right_cell/`, `focused_lower_row_separation/`,
  `focused_south_support_side/`, `focused_first_contact_visit_count/`, `focused_all_gap_sharing/` and
  `focused_north_edge_history/`, each with its `_run/` folder; `focused/` and `focused_run/`, the new driver;
  `repository_build_run/`; the session's `nanoda/`, `orchestrator_checks/` and `process/`; the subagent's
  `subagent/`; a README and a manifest.

To re-run the checks, each into a NEW destination: the verifier from the repository with the script of a disposable
checkout, its destination an ordinary directory under that checkout's `docs/` whose name does not end in
`_evidence`; the focused drivers from the repository root, each into a destination outside every evidence folder.
The usage lines of the drivers, as displayed by the subagent on 2026-12-13, have the form below; the verifier's
usage line gives `docs/<milestone>_evidence` as its example destination, while the commission asks for a name that
does not end in `_evidence`, so the first line follows the run of record and the commission, not that example. The
runs of record also used `nice -n 19`.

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
