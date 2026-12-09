# M2: first-contact visit counts and sharing at v = u + ρ + 3 (report)

Branch `lean/m2-first-contact-visit-count-shortest-gap-sharing-2026-12-09`, baseline
`91357a8bafa38c51d3ad9a3112c0713e6395fc02`. Written by the subagent from its logs and the sources; what the
orchestrating session did is taken from the session's figures, `process/briefs/session_figures_phase4.txt` in the
evidence folder as corrected and continued by its four addenda,
`process/briefs/phase5/session_figures_addendum_1.txt`, `process/briefs/phase6/session_figures_addendum_2.txt`,
`process/briefs/phase6b/session_figures_addendum_3.txt` and `process/briefs/phase6c/session_figures_addendum_4.txt`
(an "item" below is one of theirs), and named as the session's. A quotation stands in guillemets; the tag [C:n] after
it names line n of the verbatim record
`docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md` (the commission is its lines 12 to
52), and [M2:path:n] names line n of that repository file. Times are GMT and carry their date.

## 1. Status

Eight public theorems are now kernel-checked by the pinned Lean (`leanprover/lean4:v4.34.1`), each depending on
propext, Classical.choice and Quot.sound only: in `TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean`
five on the later visits of a first-contact cell, `firstContact_later_visits_pos`,
`firstContact_later_visits_mod_four`, `firstContact_four_le_later_visits_of_not_exchanged`,
`firstContact_exchanged_of_gap_three` and `firstContact_later_counts_of_gap_four_of_not_exchanged`, and in
`TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean` three on the shortest strict gap v = u + ρ + 3,
`topRight_cell_shares_iff_onGamma_succ`, `topRight_cell_not_shares_iff_onGamma_succ_succ` and
`topRight_cell_onGamma_succ_xor_succ_succ`. By the sources, the third count theorem applies the first two, the fourth
the third, the fifth the third and the second; the first shortest-gap theorem applies the fourth count theorem through
a private helper, the second rewrites with the first, and the second and third apply a private exclusivity helper. All
eight are conditional on their hypotheses and say nothing about whether a pair of returns with those hypotheses
exists. With the existing public `topRight_cell_ne_first_contact`, the three shortest-gap theorems are applied to that
theorem's own cell in an example of the session's conformance file, written at 2026-12-09 16:30:52 GMT before the
modules existed and changed after its first run in three other examples (C17, C19, C20) and nothing else, and in an
example of the subagent's file (7.2). Every statement that the commission asks for is proved as it was fixed before
the work began; the subagent found no difference between a proved statement and the commission's words, and no proof
obligation of the commission remains. The count refinement: at v = u + ρ + 4 a first-contact cell that the lap u + ρ
does not exchange has the later counts exactly 1, 2 and 1. Open, in the commission's words: «The full strict-gap
question stays open.»[C:16] Of the paper deductions of section 6 of
`docs/m2_larger_gap_first_contact_shared_curve_audit.md`, the count law of its line 88 is now proved for every
first-contact cell, and of its line 90 that at v = r + 3 the target holds exactly when q★ lies on Γ_{r+1} and fails
exactly when q★ lies on Γ_{r+2}, with the exclusive alternatives; its clauses on the lap j, on OnCompanion σ_r q★, on
m₀ = r and on the impossible triple, its sections 4 and 5 and its table are not theorems here, and the two short-gap
consequences are new, that section stating neither for every first-contact cell. The work is one local commit on the
branch; this report, which the commit adds, cannot hold its hash.

## 2. Starting point

The baseline commit `91357a8bafa38c51d3ad9a3112c0713e6395fc02` has the sole parent
`45687bc3426a63e9bbf700f2364a5ff0c5381ea6`; `lean-toolchain` reads `leanprover/lean4:v4.34.1`, and the subagent's
`lake env lean --version` printed `Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit
5045d0056413266e57c625dcd7c365b10e377c52, Release)` (2026-12-09 16:28:53 GMT). By the session's figures the baseline
has 10,510 tracked paths, 826 of them ending in `.lean` and 1,321 under `docs/m6_*`; the machine is a Mac14,2 (Apple
M2); the session created the branch at the baseline commit (reflog 2026-12-09 16:15:48 GMT) and found 17 status
entries, all untracked, nothing staged or modified.

The commission names the previous milestone's audit `docs/m2_larger_gap_first_contact_shared_curve_audit.md`, its line
92 and what to formalise; by the subagent's reading the contracts correspond to that audit's section 6 (lines 84 to
99): the count law, the v = r + 3 equivalence and, at line 92, a count-only list. Of a review it says: «The
independent review accepts the pairwise visit criterion and the shortest strict-gap classification in
docs/m2_larger_gap_first_contact_shared_curve_audit.md as paper deductions.»[C:16] «It found a further constraint at
line 92 from stageH1.»[C:16] Neither the subagent nor the session has seen that review; both know it only through
these two sentences. The session recorded the commission in
`docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md` (52 lines, 13,314 bytes, sha256
`c2f6924e893279225015cf38730f988fd3e41d20e6b8facb659822a03f4ba46f`: its own header and the commission's 41 lines). The
source snapshot is seven new files:

| path | lines | bytes | sha256 |
|---|---:|---:|---|
| `TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean` | 443 | 28,193 | `778ca1abb9b8296e2a8cff497147a3cbdce9212cf9d1e8b9460e093ebf59af24` |
| `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean` | 505 | 35,756 | `54ed2379627457b7e85eff0373b5eb40083395feb546a5d4f342c8f503fb4731` |
| `scripts/plateau_first_contact_visit_count/KernelAudit.lean` | 82 | 5,580 | `8db9becda82eba90e6219d6cccbe742ff481ddc54d17de9e01ef21866d887405` |
| `scripts/plateau_first_contact_visit_count/TheoremStatements.lean` | 20 | 1,613 | `8482b2cae9514b0ce252903cc209a751d37060d4d1dad995611ce7e5d89d4d5d` |
| `scripts/plateau_first_contact_visit_count/check_outputs.py` | 533 | 30,067 | `6503b4ff7277072afd12606f9ad3fe4e29c10bd87ec14c8a115f0492a9e1b040` |
| `scripts/plateau_first_contact_visit_count/expected_theorem_statements.txt` | 225 | 14,166 | `7cf81706b86fe01179ffb1f700e8b2944fde809f40f1253721907e670b1f5aeb` |
| `scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh` | 515 | 35,790 | `7001b8dd36ba9bccd0a356213098f0d994584d6b233f8c875fccdb4fe9a6bc26` |

No existing file was changed: at every state check of the subagent `git diff --stat` printed nothing, and its five
`shasum -c` runs found all 10,510 files of the baseline list unchanged (section 8).

## 3. The eight theorems and their contracts

The theorems lie in the namespace `TurmiteLean.Highways.PlateauFirstContactVisitCount`. Every statement begins with
`(u v ρ : Nat)`, `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v` and `FirstSinglePass u v ρ`, in this
order; with r = u + ρ:

| theorem | module | further hypotheses, in order | conclusion, in words |
|---|---|---|---|
| `firstContact_later_visits_pos` | `VisitCount` | `(y : Cell)`, `SinglePass u v ρ y` | S(y) is positive |
| `firstContact_later_visits_mod_four` | `VisitCount` | the same | S(y) % 4 = 2 if the lap r exchanges y, and 0 if not |
| `firstContact_four_le_later_visits_of_not_exchanged` | `VisitCount` | the same, then `¬ Exchanged (lapIter (u + ρ) Parity.blank) y` | 4 ≤ S(y) |
| `firstContact_exchanged_of_gap_three` | `VisitCount` | `v = u + ρ + 3`, `(y : Cell)`, `SinglePass u v ρ y` | the lap r exchanges y |
| `firstContact_later_counts_of_gap_four_of_not_exchanged` | `VisitCount` | `v = u + ρ + 4`, `(y : Cell)`, `SinglePass u v ρ y`, `¬ Exchanged (lapIter (u + ρ) Parity.blank) y` | the laps r + 1, r + 2 and r + 3 pass y exactly 1, 2 and 1 times |
| `topRight_cell_shares_iff_onGamma_succ` | `ShortestGap` | `v = u + ρ + 3`, `(c : Cell)`, the top-right conjunction of c in the walk footprint | Shares holds exactly when q★ lies on Γ_{r+1} |
| `topRight_cell_not_shares_iff_onGamma_succ_succ` | `ShortestGap` | the same | Shares fails exactly when q★ lies on Γ_{r+2} |
| `topRight_cell_onGamma_succ_xor_succ_succ` | `ShortestGap` | the same | q★ lies on Γ_{r+1} and not on Γ_{r+2}, or on Γ_{r+2} and not on Γ_{r+1} |

The elaborated statements, copied by script from the new driver's run of record
(`focused/plateau_first_contact_visit_count_theorem_statements.txt` in the evidence folder), are Lean's own print,
with fully qualified names and proof terms printed:

```
TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_visits_pos : ∀ (u v ρ : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          TurmiteLean.Highways.PlateauFirstContact.FirstSinglePass u v ρ →
            ∀ (y : TurmiteLean.Cell),
              TurmiteLean.Highways.PlateauFirstContact.SinglePass u v ρ y →
                0 <
                  (List.map
                      (fun k =>
                        TurmiteLean.Parity.visitCount
                          (TurmiteLean.Parity.lapIter (u + ρ + 1 + k) TurmiteLean.Parity.blank) y)
                      (List.range (v - (u + ρ + 1)))).sum
TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_visits_mod_four : ∀ (u v ρ : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          TurmiteLean.Highways.PlateauFirstContact.FirstSinglePass u v ρ →
            ∀ (y : TurmiteLean.Cell),
              TurmiteLean.Highways.PlateauFirstContact.SinglePass u v ρ y →
                (TurmiteLean.Parity.Exchanged (TurmiteLean.Parity.lapIter (u + ρ) TurmiteLean.Parity.blank) y →
                    (List.map
                            (fun k =>
                              TurmiteLean.Parity.visitCount
                                (TurmiteLean.Parity.lapIter (u + ρ + 1 + k) TurmiteLean.Parity.blank) y)
                            (List.range (v - (u + ρ + 1)))).sum %
                        4 =
                      2) ∧
                  (¬TurmiteLean.Parity.Exchanged (TurmiteLean.Parity.lapIter (u + ρ) TurmiteLean.Parity.blank) y →
                    (List.map
                            (fun k =>
                              TurmiteLean.Parity.visitCount
                                (TurmiteLean.Parity.lapIter (u + ρ + 1 + k) TurmiteLean.Parity.blank) y)
                            (List.range (v - (u + ρ + 1)))).sum %
                        4 =
                      0)
TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_four_le_later_visits_of_not_exchanged : ∀ (u v ρ : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          TurmiteLean.Highways.PlateauFirstContact.FirstSinglePass u v ρ →
            ∀ (y : TurmiteLean.Cell),
              TurmiteLean.Highways.PlateauFirstContact.SinglePass u v ρ y →
                ¬TurmiteLean.Parity.Exchanged (TurmiteLean.Parity.lapIter (u + ρ) TurmiteLean.Parity.blank) y →
                  4 ≤
                    (List.map
                        (fun k =>
                          TurmiteLean.Parity.visitCount
                            (TurmiteLean.Parity.lapIter (u + ρ + 1 + k) TurmiteLean.Parity.blank) y)
                        (List.range (v - (u + ρ + 1)))).sum
TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_exchanged_of_gap_three : ∀ (u v ρ : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          TurmiteLean.Highways.PlateauFirstContact.FirstSinglePass u v ρ →
            v = u + ρ + 3 →
              ∀ (y : TurmiteLean.Cell),
                TurmiteLean.Highways.PlateauFirstContact.SinglePass u v ρ y →
                  TurmiteLean.Parity.Exchanged (TurmiteLean.Parity.lapIter (u + ρ) TurmiteLean.Parity.blank) y
TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_counts_of_gap_four_of_not_exchanged : ∀
  (u v ρ : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          TurmiteLean.Highways.PlateauFirstContact.FirstSinglePass u v ρ →
            v = u + ρ + 4 →
              ∀ (y : TurmiteLean.Cell),
                TurmiteLean.Highways.PlateauFirstContact.SinglePass u v ρ y →
                  ¬TurmiteLean.Parity.Exchanged (TurmiteLean.Parity.lapIter (u + ρ) TurmiteLean.Parity.blank) y →
                    TurmiteLean.Parity.visitCount (TurmiteLean.Parity.lapIter (u + ρ + 1) TurmiteLean.Parity.blank) y =
                        1 ∧
                      TurmiteLean.Parity.visitCount (TurmiteLean.Parity.lapIter (u + ρ + 2) TurmiteLean.Parity.blank)
                            y =
                          2 ∧
                        TurmiteLean.Parity.visitCount (TurmiteLean.Parity.lapIter (u + ρ + 3) TurmiteLean.Parity.blank)
                            y =
                          1
TurmiteLean.Highways.PlateauFirstContactVisitCount.topRight_cell_shares_iff_onGamma_succ : ∀ (u v ρ : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          TurmiteLean.Highways.PlateauFirstContact.FirstSinglePass u v ρ →
            v = u + ρ + 3 →
              ∀ (c : TurmiteLean.Cell),
                (c ∈
                      TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                        (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                          (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned) u)
                        (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                          (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                          v) ∧
                    (∀ (d : TurmiteLean.Cell),
                        d ∈
                            TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                              (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                                (TurmiteLean.Parity.BlockAligned.finiteRotorSupport
                                  TurmiteLean.Parity.blank_blockAligned)
                                u)
                              (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                                (TurmiteLean.Parity.BlockAligned.finiteRotorSupport
                                  TurmiteLean.Parity.blank_blockAligned)
                                v) →
                          d.snd ≤ c.snd) ∧
                      ∀ (d : TurmiteLean.Cell),
                        d ∈
                            TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                              (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                                (TurmiteLean.Parity.BlockAligned.finiteRotorSupport
                                  TurmiteLean.Parity.blank_blockAligned)
                                u)
                              (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                                (TurmiteLean.Parity.BlockAligned.finiteRotorSupport
                                  TurmiteLean.Parity.blank_blockAligned)
                                v) →
                          d.snd = c.snd → d.fst ≤ c.fst) →
                  ((∃ y b,
                      TurmiteLean.Highways.PlateauFirstContact.SinglePass u v ρ y ∧
                        0 ≤ y.snd ∧
                          TurmiteLean.Highways.PlateauSeparation.labelDifference u v { cell := y, side := b } = 1 ∧
                            (TurmiteLean.Parity.tiling
                                  (TurmiteLean.Parity.lapIter u TurmiteLean.Parity.blank)).CurveConnected
                              { cell := c, side := TurmiteLean.Side.south } { cell := y, side := b }) ↔
                    TurmiteLean.Parity.OnGamma (TurmiteLean.Parity.lapIter (u + ρ + 1) TurmiteLean.Parity.blank)
                      { cell := c, side := TurmiteLean.Side.south })
TurmiteLean.Highways.PlateauFirstContactVisitCount.topRight_cell_not_shares_iff_onGamma_succ_succ : ∀ (u v ρ : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          TurmiteLean.Highways.PlateauFirstContact.FirstSinglePass u v ρ →
            v = u + ρ + 3 →
              ∀ (c : TurmiteLean.Cell),
                (c ∈
                      TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                        (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                          (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned) u)
                        (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                          (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                          v) ∧
                    (∀ (d : TurmiteLean.Cell),
                        d ∈
                            TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                              (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                                (TurmiteLean.Parity.BlockAligned.finiteRotorSupport
                                  TurmiteLean.Parity.blank_blockAligned)
                                u)
                              (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                                (TurmiteLean.Parity.BlockAligned.finiteRotorSupport
                                  TurmiteLean.Parity.blank_blockAligned)
                                v) →
                          d.snd ≤ c.snd) ∧
                      ∀ (d : TurmiteLean.Cell),
                        d ∈
                            TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                              (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                                (TurmiteLean.Parity.BlockAligned.finiteRotorSupport
                                  TurmiteLean.Parity.blank_blockAligned)
                                u)
                              (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                                (TurmiteLean.Parity.BlockAligned.finiteRotorSupport
                                  TurmiteLean.Parity.blank_blockAligned)
                                v) →
                          d.snd = c.snd → d.fst ≤ c.fst) →
                  ((¬∃ y b,
                        TurmiteLean.Highways.PlateauFirstContact.SinglePass u v ρ y ∧
                          0 ≤ y.snd ∧
                            TurmiteLean.Highways.PlateauSeparation.labelDifference u v { cell := y, side := b } = 1 ∧
                              (TurmiteLean.Parity.tiling
                                    (TurmiteLean.Parity.lapIter u TurmiteLean.Parity.blank)).CurveConnected
                                { cell := c, side := TurmiteLean.Side.south } { cell := y, side := b }) ↔
                    TurmiteLean.Parity.OnGamma (TurmiteLean.Parity.lapIter (u + ρ + 2) TurmiteLean.Parity.blank)
                      { cell := c, side := TurmiteLean.Side.south })
TurmiteLean.Highways.PlateauFirstContactVisitCount.topRight_cell_onGamma_succ_xor_succ_succ : ∀ (u v ρ : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          TurmiteLean.Highways.PlateauFirstContact.FirstSinglePass u v ρ →
            v = u + ρ + 3 →
              ∀ (c : TurmiteLean.Cell),
                (c ∈
                      TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                        (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                          (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned) u)
                        (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                          (TurmiteLean.Parity.BlockAligned.finiteRotorSupport TurmiteLean.Parity.blank_blockAligned)
                          v) ∧
                    (∀ (d : TurmiteLean.Cell),
                        d ∈
                            TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                              (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                                (TurmiteLean.Parity.BlockAligned.finiteRotorSupport
                                  TurmiteLean.Parity.blank_blockAligned)
                                u)
                              (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                                (TurmiteLean.Parity.BlockAligned.finiteRotorSupport
                                  TurmiteLean.Parity.blank_blockAligned)
                                v) →
                          d.snd ≤ c.snd) ∧
                      ∀ (d : TurmiteLean.Cell),
                        d ∈
                            TurmiteLean.Parity.walkFootprint TurmiteLean.Parity.blank
                              (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                                (TurmiteLean.Parity.BlockAligned.finiteRotorSupport
                                  TurmiteLean.Parity.blank_blockAligned)
                                u)
                              (TurmiteLean.Parity.returnTime TurmiteLean.Parity.blank
                                (TurmiteLean.Parity.BlockAligned.finiteRotorSupport
                                  TurmiteLean.Parity.blank_blockAligned)
                                v) →
                          d.snd = c.snd → d.fst ≤ c.fst) →
                  TurmiteLean.Parity.OnGamma (TurmiteLean.Parity.lapIter (u + ρ + 1) TurmiteLean.Parity.blank)
                        { cell := c, side := TurmiteLean.Side.south } ∧
                      ¬TurmiteLean.Parity.OnGamma (TurmiteLean.Parity.lapIter (u + ρ + 2) TurmiteLean.Parity.blank)
                          { cell := c, side := TurmiteLean.Side.south } ∨
                    ¬TurmiteLean.Parity.OnGamma (TurmiteLean.Parity.lapIter (u + ρ + 1) TurmiteLean.Parity.blank)
                          { cell := c, side := TurmiteLean.Side.south } ∧
                      TurmiteLean.Parity.OnGamma (TurmiteLean.Parity.lapIter (u + ρ + 2) TurmiteLean.Parity.blank)
                        { cell := c, side := TurmiteLean.Side.south }
```

The commission's notation: «Write r = u + ρ, σₘ = lapIter m Parity.blank, Tₘ = tiling σₘ, Γₘ for the origin curve of
σₘ, δ = labelDifference u v, and cₘ(y) = visitCount σₘ y.»[C:20] «For any prescribed y with SinglePass u v ρ y define
S(y) as the natural sum of cₘ(y) over r < m < v, excluding both endpoints.»[C:20] «A sum over offsets in List.range
(v - (r + 1)) is equivalent.»[C:20] «Prescribe the top-right c★ of walkFootprint Parity.blank (t u) (t v), where
t(i) = returnTime Parity.blank blank_blockAligned.finiteRotorSupport i.»[C:33] «Fix q★ = ⟨c★, Side.south⟩.»[C:33]
Shares is «∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ δ ⟨y,b⟩ = 1 ∧ Tᵤ.CurveConnected q★ ⟨y,b⟩.»[C:35-36]
The statements write r as `u + ρ`, σₘ as `lapIter m Parity.blank`, Tₘ as `tiling (lapIter m Parity.blank)`, Γₘ through
`OnGamma` (`TurmiteLean/Parity/Lap.lean:27`), δ as `labelDifference`
(`TurmiteLean/Highways/PlateauSeparation/Shadow.lean:51`) `u v`, cₘ(y) through `visitCount`
(`TurmiteLean/Parity/Lap.lean:70`), t(i) in full, c★ as the bound variable `c` and q★ as `⟨c, Side.south⟩`. S(y) has
no definition, a decision of the session (the modules declare theorems only): each statement writes «((List.range (v -
(u + ρ + 1))).map (fun k => visitCount (lapIter (u + ρ + 1 + k) Parity.blank)
y)).sum»[M2:TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean:311-312], the sum over r < m < v by
offsets, as the commission allows. Shares has none either: the first equivalence writes it on its left and the
complementary statement under `¬`, both as «∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ labelDifference u v
⟨y, b⟩ = 1 ∧ (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨y,
b⟩»[M2:TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean:436-437].

The contracts, one by one:

- «Prove for every such y that S(y) > 0, and that S(y) % 4 equals 2 if Exchanged σᵣ y and 0 otherwise.»[C:22] The
  first two count theorems, for every y with `SinglePass u v ρ y`.
- «In particular, an unexchanged contact needs at least four further visits counted with multiplicity.»[C:22] The
  third; S(y) adds visit counts, each the number of arcs of y on a lap's origin curve.
- «Keep y fixed as the contact supplied in the statement.»[C:22] In the five count theorems y is bound before
  `SinglePass u v ρ y`.
- «If v = r + 3, every first-contact y is exchanged by lap r.»[C:25] and «If v = r + 4 and a first-contact y is
  unexchanged by r, then cᵣ₊₁(y) = 1 ∧ cᵣ₊₂(y) = 2 ∧ cᵣ₊₃(y) = 1.»[C:26-27] The fourth and fifth, public theorems by
  the session's choice among the commission's «Derive two public consequences or independently checked contract
  instances.»[C:24]
- «Use the same membership, maximum-row and maximum-column-on-that-row conjunction as the accepted public theorems at
  45687bc3.»[C:33] The hypothesis on c is that conjunction written out; by the session's script it is byte-identical
  (649 bytes), in its four occurrences in `ShortestGap.lean`, to that of the two public theorems of
  `TurmiteLean/Highways/PlateauSouthSupportSide/` at 45687bc3.
- «Publish a Lean theorem equivalent to Shares ↔ OnGamma σᵣ₊₁ q★. Check the complementary statement ¬ Shares ↔ OnGamma
  σᵣ₊₂ q★.»[C:38] The first two shortest-gap theorems. «Derive the exclusive alternatives for q★.»[C:38] The third.
- «Use no hypothesis about the +2 slide, the history label at q★, an exchange on its curve, or a preselected sharing
  contact.»[C:38] No statement has a hypothesis on `BlankReturnDataEq (u + 2) (v + 2)` or its negation or on a history
  label. The three shortest-gap statements have none on an exchange on the curve of q★ and none on a chosen sharing
  contact; y and b in Shares are existential. The third and fifth count theorems assume that the lap r does not
  exchange their prescribed y.
- «Keep the new public statements usable independently of the paper chronology.»[C:46] The statements use repository
  declarations only and name no lap j or triple of the audit.
- «Check the contracts with separately written Lean examples, including the prescribed c★ from
  topRight_cell_ne_first_contact.»[C:46] Two conformance files (7.2): the session's, whose example C8 obtains the cell
  of `topRight_cell_ne_first_contact` once and applies the three shortest-gap theorems to it, and the subagent's,
  written without sight of the session's, whose part (v) obtains that cell once and proves for it the top-right
  conjunction, its single departure, that it differs from every first-contact cell, δ = 1 at its south side and the
  three shortest-gap conclusions.

A hypothesis kept although others imply it: `u < v` in the five statements with a gap equality; the statements show no
other.

## 4. Proof of the count law and of its two short-gap consequences

Lines are those of `VisitCount.lean` (`TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean`). The proof
follows the commission's route without departing from it, adding seven list-sum helpers and `toggleOn_of` beside
`field_eq_toggle`. `Classical.byContradiction` stands at line 265, in `support_side_later_lap`, for a lap carrying the
support side, and at line 374, in `firstContact_exchanged_of_gap_three`, for the exchange; these are its explicit
calls, and other steps depend on `Classical.choice` too (for example the generated
`firstContact_later_visits_pos._proof_1_2`, row 18 of the inventory in 7.3). The one `decide`, at line 219, ranges
over the sixteen pairs (a, s) of symbols of `Fin 4`.

### 4.1 The total increment at a mask cell

| the commission's sentence | where | declarations used |
|---|---|---|
| «Derive the law from lapIter_succ', lapSymbols, field_eq_toggle, flip0, zero_below and exchanged_single_iff.»[C:22] | lines 194–195, 217–219, 228, 246, 302 and 343 | `lapIter_succ'` (`TurmiteLean/Parity/Returns.lean:112`), `lapSymbols` (`TurmiteLean/Parity/Lap.lean:84`), `field_eq_toggle` (`TurmiteLean/Highways/PlateauSeparation/Shadow.lean:66`), `flip0` (`TurmiteLean/Parity/ComponentToggle.lean:62`), `zero_below` (`TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:97`), `exchanged_single_iff` (`TurmiteLean/Parity/Lap.lean:167`) |
| «At a mask cell the total increment from u to v is 1 modulo 4 for an even starting symbol and 3 modulo 4 for an odd one.»[C:22] | `mask_total_increment`, lines 210–220 | `field_eq_toggle`, `toggleOn_of` (`TurmiteLean/Parity/ComponentToggle.lean:84`), `flip0` |

```lean
private theorem sum_range_succ (f : Nat → Nat) (n : Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
```

```lean
private theorem increment_add (a b : Nat) : increment (a + b) = increment a + increment b := by
```

```lean
private theorem symbol_succ (m : Nat) (x : Cell) :
    lapIter (m + 1) Parity.blank x =
      lapIter m Parity.blank x + increment (visitCount (lapIter m Parity.blank) x) := by
```

```lean
private theorem symbol_after_laps (i : Nat) (x : Cell) : ∀ n,
    lapIter (i + n) Parity.blank x =
      lapIter i Parity.blank x +
        increment (((List.range n).map (fun k => visitCount (lapIter (i + k) Parity.blank) x)).sum) := by
```

```lean
private theorem mask_total_increment (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u ≤ v)
    (h : BlankReturnDataEq u v) (x : Cell) (hx : returnMask u v x) :
    (parity (lapIter u Parity.blank x) = 0 →
      ((List.range (v - u)).map (fun k => visitCount (lapIter (u + k) Parity.blank) x)).sum % 4 = 1) ∧
    (parity (lapIter u Parity.blank x) = 1 →
      ((List.range (v - u)).map (fun k => visitCount (lapIter (u + k) Parity.blank) x)).sum % 4 = 3) := by
```

| helper | the argument |
|---|---|
| `sum_range_succ` (`VisitCount.lean:122`) | It rewrites `List.range (n + 1)` as `List.range n` with n appended. The core lemmas on `map` and `sum` then split off the last term (lines 124 and 125). |
| `increment_add` (`VisitCount.lean:186`) | It is the additivity of `increment` (`TurmiteLean/Parity/Symbols.lean:43`) in `Fin 4`. `Fin.ext` reduces it to the values, and arithmetic modulo 4 closes it (lines 187 and 188). |
| `symbol_succ` (`VisitCount.lean:191`) | It is the actual symbol update: by `lapIter_succ'` the field at m + 1 is `lapSymbols` of the field at m. By the definition of `lapSymbols` its value at x is the symbol plus the increment of the visit count, so `rfl` closes it (line 195). |
| `symbol_after_laps` (`VisitCount.lean:198`) | It iterates `symbol_succ` by induction on the number n of laps (lines 202 to 207). The base case uses `add_increment_zero` (`TurmiteLean/Parity/Symbols.lean:48`), the step `sum_range_succ`, `increment_add` and `symbol_add_assoc` (`TurmiteLean/Parity/Realisation.lean:42`). |
| `mask_total_increment` (`VisitCount.lean:210`) | It applies `symbol_after_laps` from u over v − u laps and rewrites the field at v, at a cell of M, into `flip0` of the field at u (line 217). The table decided at lines 218 and 219 shows that `flip0 a = a + s` forces s = 1 for an even a and s = 3 for an odd a, s being the increment of the summed counts. |

### 4.2 The residue of the later visits

«Remove the single visit on r.»[C:22]

```lean
private theorem sum_range_one (f : Nat → Nat) : ((List.range 1).map f).sum = f 0 := by
```

```lean
private theorem sum_range_eq_zero (f : Nat → Nat) :
    ∀ n, (∀ k, k < n → f k = 0) → ((List.range n).map f).sum = 0 := by
```

```lean
private theorem sum_range_split (g : Nat → Nat) (i a : Nat) : ∀ b,
    ((List.range (a + b)).map (fun k => g (i + k))).sum =
      ((List.range a).map (fun k => g (i + k))).sum + ((List.range b).map (fun k => g (i + a + k))).sum := by
```

```lean
private theorem symbol_at_contact (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (hρ : FirstSinglePass u v ρ) (y : Cell) (hy : SinglePass u v ρ y) :
    lapIter (u + ρ) Parity.blank y = lapIter u Parity.blank y := by
```

```lean
private theorem later_visits_mod_four_of_parity (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (y : Cell) (hy : SinglePass u v ρ y) :
    (parity (lapIter u Parity.blank y) = 0 →
      ((List.range (v - (u + ρ + 1))).map
          (fun k => visitCount (lapIter (u + ρ + 1 + k) Parity.blank) y)).sum % 4 = 0) ∧
    (parity (lapIter u Parity.blank y) = 1 →
      ((List.range (v - (u + ρ + 1))).map
          (fun k => visitCount (lapIter (u + ρ + 1 + k) Parity.blank) y)).sum % 4 = 2) := by
```

| helper | the argument |
|---|---|
| `sum_range_one` (`VisitCount.lean:128`) | It is the case n = 0 of `sum_range_succ`. The empty sum is rewritten away (line 130). |
| `sum_range_eq_zero` (`VisitCount.lean:163`) | It proves by induction on n that a sum of vanishing terms is 0. The step uses `sum_range_succ` (line 172). |
| `sum_range_split` (`VisitCount.lean:175`) | It splits a sum of terms g (i + k) over `List.range (a + b)` after its first a terms. The proof is an induction on b (lines 179 to 183). |
| `symbol_at_contact` (`VisitCount.lean:223`) | For a first-contact cell, `zero_below` makes every count c_{u+k}(y) with k < ρ vanish (line 228). So `symbol_after_laps` gives σ_r(y) = σ_u(y). |
| `later_visits_mod_four_of_parity` (`VisitCount.lean:232`) | It splits the total of `mask_total_increment` at y after the laps u, …, r − 1, which contribute 0, and after the lap r, whose count is the single visit of `SinglePass` (lines 242 to 249), using u + ρ < v from `firstSinglePass_lt` (`TurmiteLean/Highways/PlateauFirstContact/Contact.lean:159`). The rest is S(y), so S(y) % 4 is 0 for an even σ_u(y) and 2 for an odd one (lines 250 to 257). |

`firstContact_later_visits_mod_four` (line 331) reads the exchange off that parity, by `exchanged_single_iff` at the
count 1 (line 343) and `parity_cases` (`TurmiteLean/Parity/Symbols.lean:71`).

### 4.3 Strict positivity

«For strict positivity use a support side of this y, the constancy of its history off the origin curves and
labelDifference_zero_on_gamma through r.»[C:22] «A residue of zero alone allows an empty tail.»[C:22]

```lean
private theorem term_le_sum_range (f : Nat → Nat) : ∀ n k, k < n → f k ≤ ((List.range n).map f).sum := by
```

```lean
private theorem support_side_later_lap (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) :
    ∃ m, ρ < m ∧ m < v - u ∧ OnGamma (lapIter (u + m) Parity.blank) q := by
```

| helper | the argument |
|---|---|
| `term_le_sum_range` (`VisitCount.lean:146`) | Every term of a sum over `List.range n` is at most the sum. The proof is an induction on n with `sum_range_succ` (lines 147 to 160). |
| `support_side_later_lap` (`VisitCount.lean:260`) | If no lap u + m with m < v − u carried the half-edge (`Classical.byContradiction`, line 265), `historyParity_blank_const_off_gamma` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:69`) would keep its label from u to v and δ would be 0 by `parity_double` (`TurmiteLean/Parity/Propagation.lean:30`); `labelDifference_zero_on_gamma` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:93`) excludes m ≤ ρ, through r (lines 281 to 283). It follows the proof of the private `onGamma_next_lap` (`TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:126`) except at its gap step, and takes no gap equality. |

`firstContact_later_visits_pos` (line 309) does not use the residue, whose value 0 would allow S(y) = 0:
`singlePass_support_side` (`TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean:153`) gives a side b with
δ⟨y, b⟩ = 1 (line 314), `support_side_later_lap` a lap after r whose origin curve carries ⟨y, b⟩ (line 315), which
therefore passes y (`visitCount_zero_iff` (`TurmiteLean/Parity/Lap.lean:183`)), and `term_le_sum_range` bounds that
count by S(y). The third count theorem (line 357) combines positivity and the residue 0.

### 4.4 The two short-gap consequences

```lean
private theorem sum_range_two (f : Nat → Nat) : ((List.range 2).map f).sum = f 0 + f 1 := by
```

```lean
private theorem sum_range_three (f : Nat → Nat) : ((List.range 3).map f).sum = f 0 + f 1 + f 2 := by
```

```lean
private theorem visitCount_le_one_of_odd (m : Nat) (x : Cell) (hodd : parity (lapIter m Parity.blank x) = 1) :
    visitCount (lapIter m Parity.blank) x ≤ 1 := by
```

```lean
private theorem odd_after_unexchanged_single (r : Nat) (y : Cell) (hc : visitCount (lapIter r Parity.blank) y = 1)
    (hne : ¬ Exchanged (lapIter r Parity.blank) y) : parity (lapIter (r + 1) Parity.blank y) = 1 := by
```

| helper | the argument |
|---|---|
| `sum_range_two` (`VisitCount.lean:134`), `sum_range_three` (`VisitCount.lean:140`) | They write the sums over two and three offsets as their terms. Each is one step of `sum_range_succ` from the previous case. |
| `visitCount_le_one_of_odd` (`VisitCount.lean:286`) | By `stageH1` and the definition of `H1` a cell passed twice has an even symbol (line 291). So with `visitCount_le_two` an odd symbol leaves at most one visit. |
| `odd_after_unexchanged_single` (`VisitCount.lean:297`) | The symbol at r is even, or the lap r would exchange the singly passed cell by `exchanged_single_iff` (lines 299 to 302). One increment by 1 then makes it odd at r + 1 (line 303). |

The commission's line 18 (line 29 of the record), sentence by sentence:

| the commission's sentence | where | declarations used |
|---|---|---|
| «Use stageH1 (Parity/Returns.lean:179), the definition of H1 (Parity/Realisation.lean:36), and the actual symbol update.»[C:29] | `visitCount_le_one_of_odd`, lines 286–294; the update is `symbol_succ` | `stageH1` (`TurmiteLean/Parity/Returns.lean:179`), `H1` (`TurmiteLean/Parity/Realisation.lean:36`), `visitCount_le_two` (`TurmiteLean/Parity/Lap.lean:73`) |
| «An unexchanged singleton starts even and leaves an odd symbol at r + 1.»[C:29] | `odd_after_unexchanged_single`, lines 297–303 | `exchanged_single_iff`, `parity_add` (`TurmiteLean/Parity/Symbols.lean:45`), `parity_increment_one` (`TurmiteLean/Parity/Symbols.lean:51`), `parity_zero_add` (`TurmiteLean/Parity/Decision.lean:29`) |
| «A lap entering with an odd symbol can contribute at most one visit.»[C:29] | `visitCount_le_one_of_odd` | as in the first row |
| «With two remaining laps the sum is at most three.»[C:29] | `firstContact_exchanged_of_gap_three`, lines 374–384: S(y) = c_{r+1}(y) + c_{r+2}(y) ≤ 1 + 2, against 4 ≤ S(y) | `sum_range_two` |
| «With three remaining laps it must be four.»[C:29] | `firstContact_later_counts_of_gap_four_of_not_exchanged`, lines 398–406: 4 ≤ S(y), S(y) % 4 = 0, c_{r+1}(y) ≤ 1 and c_{r+3}(y) ≤ 2; c_{r+2}(y) ≤ 2 enters with the case analysis (line 429), and S(y) = 4 follows without being stated as a step | `sum_range_three`, `visitCount_cases` |
| «If the first count were zero, the second lap would still enter odd.»[C:29] | step `f0`, lines 408–413 | `symbol_succ`, `add_increment_zero` |
| «If the first two counts were one each, the third would enter odd.»[C:29] | step `f1`, lines 415–422 | `symbol_succ`, `parity_add`, `parity_increment_one`, `parity_double`, `parity_zero_add` |

The case analysis by `visitCount_cases` (`TurmiteLean/Parity/Lap.lean:79`), lines 426 to 435, leaves the counts 1, 2
and 1: a first count 0 gives S(y) ≤ 0 + 1 + 2; first counts (1, 0) or (1, 1) give S(y) ≤ 3; (1, 2) leave c_{r+3}(y) =
1 by the residue; and a first count 2 contradicts c_{r+1}(y) ≤ 1.

## 5. Proof of the shortest strict-gap equivalence

Lines are those of `ShortestGap.lean` (`TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean`). q★ =
⟨c★, south⟩ is fixed throughout: each statement binds c★ as `c` with its conjunction and writes q★ as `⟨c,
Side.south⟩`; the helpers call the half-edge `q`. ρ is odd at this gap because u and v are odd and v − u = ρ + 3, not
by `gap_bound_parity` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:143`), as the session's first brief had
said (item 6 of `process/my_failures.txt`); no proof uses that parity. `Classical.byContradiction` stands at lines 183
(in a copied helper), 252 (the row of y), 277 (a lap carrying a half-edge with δ = 1) and 394 (the lap r + 1), and
`by_cases` splits on two memberships at lines 332 and 333; no claim is made that these are the only classical steps.

### 5.1 From the next lap to a shared curve

«For the implication from next-lap membership, reuse the reasoning in
TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:153–253 and the public south-side and lower-row
theorems.»[C:40] «Supply the attachment and transfer its connection from Tᵣ to Tᵤ under whole-component tile
agreement.»[C:40] «The equality-case theorem itself takes v = r + 2.»[C:40] «Private helpers in frozen modules are
proof guides.»[C:40]

```lean
private theorem shares_of_onGamma_succ (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1))
    (hg : OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨c, Side.south⟩) :
    ∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ labelDifference u v ⟨y, b⟩ = 1 ∧
      (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩ := by
```

`shares_of_onGamma_succ` (line 222) proves Shares from q★ on Γ_{r+1} and has no gap equality among its hypotheses.
δ(q★) = 1 comes from `topRight_cell_south_support_side`
(`TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean:348`), line 238. `onCompanion_of_onGamma_next` gives
`OnCompanion` (`TurmiteLean/Parity/Companions.lean:34`) at σ_r and with it the attachment (line 240): a cell y with
`AttachedAt` (`TurmiteLean/Parity/Companions.lean:30`), passed once and exchanged by the lap r, with a side b
connected to q★ in T_r; `connection_transfer` carries that connection to T_u under the whole-component tile agreement
(line 242). Then δ⟨y, b⟩ = 1 by constancy, y lies in M by `changeMask_of_sides_ne` with a side on Γ_r (`gammaCell_iff`
(`TurmiteLean/Parity/Companions.lean:43`)), and 0 ≤ y.2 follows from the lower-row theorem
`topRight_cell_not_connected_lower_support` (`TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean:121`)
at s = `Side.south` (lines 252 to 255).

Six private helpers of `SharedBaseCurve.lean` are proved again, statement and proof unchanged (a private declaration
is invisible to other modules); by the session's script each is byte-identical to its model:

```lean
private theorem arcEntry_label_eq {σ : SymbolField} {V : Cell → Bool} {δ : Labels} (hδ : AdmissibleChange σ V δ)
    (x : Cell) (s : Side) : δ ⟨x, arcEntry (oddColour x) (tiling σ x) s⟩ = δ ⟨x, s⟩ := by
```

```lean
private theorem changeMask_of_sides_ne {σ : SymbolField} {V : Cell → Bool} {δ : Labels}
    (hδ : AdmissibleChange σ V δ) (x : Cell) (s₁ s : Side) (hne : δ ⟨x, s₁⟩ ≠ δ ⟨x, s⟩) : changeMask δ x := by
```

```lean
private theorem onCompanion_of_onGamma_next (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (hg : OnGamma (lapIter (u + ρ + 1) Parity.blank) q) :
    OnCompanion (lapIter (u + ρ) Parity.blank) q := by
```

```lean
private theorem component_cell_unvisited (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (z : Cell) (s₁ : Side)
    (hz : (tiling (lapIter u Parity.blank)).CurveConnected q ⟨z, s₁⟩) :
    ∀ k, k < ρ → visitCount (lapIter (u + k) Parity.blank) z = 0 := by
```

```lean
private theorem component_tile_agree (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (z : Cell) (s₁ : Side)
    (hz : (tiling (lapIter u Parity.blank)).CurveConnected q ⟨z, s₁⟩) :
    ∀ k, k ≤ ρ → tiling (lapIter (u + k) Parity.blank) z = tiling (lapIter u Parity.blank) z := by
```

```lean
private theorem connection_transfer (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (p : LatticeHalfEdge)
    (hp : (tiling (lapIter (u + ρ) Parity.blank)).CurveConnected p q) :
    (tiling (lapIter u Parity.blank)).CurveConnected q p := by
```

| helper | its model | the argument |
|---|---|---|
| `arcEntry_label_eq` (`ShortestGap.lean:130`) | `arcEntry_label_eq` (`TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:94`) | An admissible δ takes one value on each tile arc. The entry side of the arc through s is s or its mate, and the field `arc_constant` covers the mate. |
| `changeMask_of_sides_ne` (`ShortestGap.lean:138`) | `changeMask_of_sides_ne` (`TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:102`) | Two sides of a cell with different δ are neither equal nor mates, so the entry sides of their two arcs are the cell's two entry sides (`arcEntry_pair`, line 151). δ at an arc's entry side is δ at the side (`arcEntry_label_eq`, lines 148 and 149), so δ differs on the two entry sides, which is `changeMask`: the cell lies in M. |
| `onCompanion_of_onGamma_next` (`ShortestGap.lean:162`) | `onCompanion_of_onGamma_next` (`TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:153`) | `lapIter_succ'` and `onGamma_lap_confined` (`TurmiteLean/Parity/Companions.lean:93`) put a half-edge of Γ_{r+1} on Γ_r or on a companion of σ_r. δ = 1 excludes Γ_r by `labelDifference_zero_on_gamma` at k = ρ. |
| `component_cell_unvisited` (`ShortestGap.lean:175`) | `component_cell_unvisited` (`TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:166`) | A cell of the T_u curve of q has δ = 1 on that side; a visit by a lap u + k with k < ρ would give it a side with δ = 0. That puts it in M, where `zero_below` forbids the visit (`Classical.byContradiction`, line 183). |
| `component_tile_agree` (`ShortestGap.lean:191`) | `component_tile_agree` (`TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:182`) | By induction on k ≤ ρ, such a cell is unvisited, hence not exchanged (`not_exchanged_of_zero` (`TurmiteLean/Parity/Lap.lean:176`)). Each lap therefore keeps its tile (`tiling_lap_of_not` (`TurmiteLean/Parity/Lap.lean:143`)). |
| `connection_transfer` (`ShortestGap.lean:209`) | `connection_transfer` (`TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:200`) | T_r and T_u agree on every cell of the T_u curve of q. `connected_iff_of_agree` (`TurmiteLean/Parity/ContactPersistence.lean:47`) then turns the T_r connection into a T_u connection. |

The gap equality: `topRight_cell_shared_base_curve`
(`TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:220`) passes it once, «have hg := onGamma_next_lap
u v ρ hu hv huv h hρ hgap ⟨c, Side.south⟩
hq»[M2:TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:235], to the private `onGamma_next_lap`; the
new helper replaces that step by its hypothesis that q★ lies on Γ_{r+1}.

### 5.2 From a shared curve to the next lap

```lean
private theorem onGamma_succ_or_succ_succ (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) :
    OnGamma (lapIter (u + ρ + 1) Parity.blank) q ∨ OnGamma (lapIter (u + ρ + 2) Parity.blank) q := by
```

```lean
private theorem flip_label_off_gamma {σ : SymbolField} {V : Cell → Bool} {o : Parity} (C : Certificate σ V o)
    (x : Cell) (s : Side) (hc : visitCount σ x = 1) (hx : Exchanged σ x) (hs : ¬ OnGamma σ ⟨x, s⟩) :
    C.τ ⟨x, s⟩ = o + 1 := by
```

```lean
private theorem onGamma_succ_of_shares (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (y : Cell) (b : Side) (hy : SinglePass u v ρ y)
    (hb : labelDifference u v ⟨y, b⟩ = 1) (hconn : (tiling (lapIter u Parity.blank)).CurveConnected q ⟨y, b⟩) :
    OnGamma (lapIter (u + ρ + 1) Parity.blank) q := by
```

| helper | the argument |
|---|---|
| `onGamma_succ_or_succ_succ` (`ShortestGap.lean:272`) | As in `support_side_later_lap`, some lap u + m with m < v − u carries a half-edge with δ = 1 (`Classical.byContradiction`, line 277) and none with m ≤ ρ does. At v = u + ρ + 3 only m = ρ + 1 and m = ρ + 2 remain (line 292). |
| `flip_label_off_gamma` (`ShortestGap.lean:342`) | For a cell passed once and exchanged, one entry side lies on Γ and the arc through a side s off Γ is the other one. The flip law of the entry side on Γ gives the label at s the origin label plus one. |
| `onGamma_succ_of_shares` (`ShortestGap.lean:361`) | It takes the parts of Shares as hypotheses. It follows the commission's sentences, as the next table shows. |

| the commission's sentence | where | how, and declarations used |
|---|---|---|
| «For the reverse implication, the visit-count result above gives exchange at r for the sharing contact y.»[C:42] | lines 367–368 | `firstContact_exchanged_of_gap_three` at y: the count module's theorem applied |
| «Its support side b is off Γᵣ and the other arc is traversed.»[C:42] | lines 370–374; `flip_label_off_gamma` | δ = 0 on Γ_{u+m} for m ≤ ρ (`labelDifference_zero_on_gamma`), so ⟨y, b⟩ is off Γ_r; y is passed once (`visitCount_one_iff` (`TurmiteLean/Parity/Lap.lean:221`)), so the traversed arc is the other one (`label_arcEntry` (`TurmiteLean/Parity/Certificate.lean:71`), `onGamma_arcEntry` (`TurmiteLean/Parity/Lap.lean:52`)) |
| «Use the flip law and history-label constancy to identify the earlier label at b with natParity (r + 1).»[C:42] | lines 376–383 | at r = u + ρ, `stageCertificate` (`TurmiteLean/Parity/Returns.lean:174`), whose labels are the history labels (`stageCertificate_eq_history` (`TurmiteLean/Parity/History.lean:109`)), and the flip law (`flip_law_fst` (`TurmiteLean/Parity/Propagation.lean:50`), `flip_law_snd` (`TurmiteLean/Parity/Propagation.lean:59`)) give the origin label plus one; at u the same label by constancy; `originIter_eq` (`TurmiteLean/Parity/Transport.lean:87`) and `natParity_succ` (`TurmiteLean/Parity/Transport.lean:80`) make it natParity (u + ρ + 1) |
| «The base connection gives the same earlier label at q★.»[C:42] | lines 385–392 | the certificate at u is constant along T_u curves (`constant_on_connected` (`TurmiteLean/Parity/Certificate.lean:48`)) |
| «The first later lap carrying q★ has the parity of that label by gamma_label and historyParity_blank_const_off_gamma.»[C:42] | lines 394–416 | if q★ is not on Γ_{r+1}, it is on Γ_{r+2}; constancy gives it natParity (u + ρ + 1) at r + 2, and `gamma_label` (`TurmiteLean/Parity/Propagation.lean:37`) on Γ_{r+2} gives natParity (u + ρ + 1) + 1, a contradiction (`parity_eq_zero_of_add_eq_self` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:58`)) |
| «Only r + 1 and r + 2 lie strictly between r and v.»[C:42] | `onGamma_succ_or_succ_succ`, line 292 | index arithmetic at v = u + ρ + 3 |

«Justify each time index and tiling.»[C:42] The label of ⟨y, b⟩ is read at the return index r from the certificate of
σ_r, whose curves are those of T_r (lines 376 to 379), and at u as the history label, constant over the laps u, …, r −
1 (line 382); that of q★ at u from the certificate of σ_u along the T_u connection of Shares (lines 386 to 390), and
at r + 2 as the history label, constant over the laps u, …, r + 1 (lines 409 and 410), against the certificate of
σ_{r+2} on Γ_{r+2}, a curve of T_{r+2} (lines 411 to 413). δ is read at u and v; the connection of Shares is in T_u,
the attachment's of 5.1 in T_r.

### 5.3 Exclusivity and the complementary statement

«For exclusivity one may use the parity update at the fixed half-edge over these two laps, or its one-departure
argument.»[C:42]

```lean
private theorem history_label_succ (m : Nat) (p : LatticeHalfEdge) :
    historyParity Parity.blank blank_blockAligned (m + 1) p =
      historyParity Parity.blank blank_blockAligned m p + gammaParity (lapIter m Parity.blank) p := by
```

```lean
private theorem onGamma_succ_xor_succ_succ (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) :
    (OnGamma (lapIter (u + ρ + 1) Parity.blank) q ∧ ¬ OnGamma (lapIter (u + ρ + 2) Parity.blank) q) ∨
      (¬ OnGamma (lapIter (u + ρ + 1) Parity.blank) q ∧ OnGamma (lapIter (u + ρ + 2) Parity.blank) q) := by
```

The module uses the parity update at q★ over the laps r + 1 and r + 2, not the one-departure argument:

| helper | the argument |
|---|---|
| `history_label_succ` (`ShortestGap.lean:259`) | The labels of the stage certificates are the history labels (`stageCertificate_eq_history`), and `stageCertificate_succ_τ` (`TurmiteLean/Parity/ContactParity.lean:126`) gives the one-lap update. So the label at m + 1 is that at m plus `gammaParity` (`TurmiteLean/Parity/Lap.lean:63`), the indicator of Γ_m. |
| `onGamma_succ_xor_succ_succ` (`ShortestGap.lean:303`) | The label of q★ is constant from u to r + 1, q★ being off the laps u, …, r; two updates reach v = r + 3, so δ(q★) is the sum of the two indicators, by a `decide` over the eight triples of parities (line 328). `by_cases` on the two memberships leaves both or neither against δ(q★) = 1, each refuted by a `decide` on a closed parity sum (lines 335 and 339, with `gammaParity_of` (`TurmiteLean/Parity/Lap.lean:105`) and `gammaParity_of_not` (`TurmiteLean/Parity/Lap.lean:107`)). |

These three `decide` steps range over parities only. The third theorem (line 481) applies this helper at q★; the
complementary statement (line 455) rewrites with the first theorem (line 472) and closes by the alternatives.

«An alternative proof of the exact contracts is welcome.»[C:42] The proof is not such an alternative: it follows the
commission's route, fixing the first later lap as r + 1 by excluding r + 2; the alternatives use neither equivalence.

## 6. The count refinement and the scope of the result

The refinement that the commission asks the report to record: «This removes (0,2,2) and (1,1,2) from the count-only
list at line 92 of the paper audit.»[C:29] «Give this as a necessary local condition.»[C:29] «The three failure
triples in its table describe first-visit, first-exchange and sweep laps and are a different classification.»[C:29]
Line 92 of the audit:

> «v = r + 4. No contradiction was derived from the count in any of the six triples; for (r, r+1, r+2) it leaves (c_{r+1}(z), c_{r+2}(z), c_{r+3}(z)) ∈ {(0, 2, 2), (1, 1, 2), (1, 2, 1)}.»[M2:docs/m2_larger_gap_first_contact_shared_curve_audit.md:92]

`firstContact_later_counts_of_gap_four_of_not_exchanged` concerns any first-contact cell y (`SinglePass u v ρ y`) that
the lap r does not exchange, for any u, v and ρ with the five common hypotheses and v = u + ρ + 4: its counts at r +
1, r + 2 and r + 3 are 1, 2 and 1, which excludes (0, 2, 2) and (1, 1, 2). The audit's list is for a cell z of C★, the
T_u curve of q★, passed by the lap r in the triple (r, r+1, r+2); by the audit's paper deductions (its section 4 and
item (L3)) such a z is a first-contact cell not exchanged by the lap r, so the theorem applies to it, a link that
rests on those paper deductions. The theorem is a necessary local condition: it does not show that such a cell or such
a pair exists. At v = r + 3, for such a z, the audit's line 90 concludes «The triple (r, r+1, r+2) is
impossible.»[M2:docs/m2_larger_gap_first_contact_shared_curve_audit.md:90] by the count;
`firstContact_exchanged_of_gap_three` states the count consequence for every first-contact cell, again as a necessary
condition, and that paragraph's equivalence is the pair of theorems of section 5, conditional in the same way.

The scope: «The full strict-gap question stays open.»[C:16] «Keep base-anchor and terminal reachability audits for
later.»[C:52] The theorems do not say which alternative occurs at v = u + ρ + 3, say nothing about sharing when v >
u + ρ + 3, identify the sharing contact with no named cell, give no base anchor and nothing for the terminal question,
and none states that a pair satisfying its hypotheses exists, or that none does.

## 7. Verification

### 7.1 Builds

«Build each new module explicitly and run the repository build serially on the M2.»[C:46] The subagent's builds and
compiles of the two modules (every exit status 0; no output line with warning, error or sorry; each `lake env lean`
printed only the `#print axioms` lines, each [propext, Classical.choice, Quot.sound]):

| phase | command | start–end (GMT, 2026-12-09) | result |
|---|---|---|---|
| 1 | `lake build TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount` | 16:51:39–16:51:42 | `Build completed successfully (182 jobs).`, the module built (1.8s) |
| 1 | `lake env lean` on `VisitCount.lean` | 16:55:58–16:56:00 | five axioms lines |
| 1 | `lake build TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap` | 16:57:49–16:57:51 | `Build completed successfully (187 jobs).`, the module built (1.3s) |
| 1 | `lake env lean` on `ShortestGap.lean` | 16:59:52–16:59:53 | three axioms lines |
| 1 | `lake build` | 17:00:06 | `Build completed successfully (35 jobs).` |
| 1b | `lake build` of `VisitCount` | 17:20:28–17:20:31 | 182 jobs, the module built (3.4s) |
| 1b | `lake env lean` on `VisitCount.lean` | 17:21:08 | five axioms lines |
| 1b | `lake build` of `ShortestGap` | 17:21:12–17:21:13 | 187 jobs, the module built (553ms) |
| 1b | `lake env lean` on `ShortestGap.lean` | 17:21:29–17:21:30 | three axioms lines |
| 1c | `lake build` of `VisitCount` | 17:30:14–17:30:18 | 182 jobs, the module built (3.2s) |
| 1c | `lake env lean` on `VisitCount.lean` | 17:30:18 | five axioms lines |
| 1c | `lake build` of `ShortestGap` | 17:30:28 | 187 jobs, the module built (513ms) |
| 1c | `lake env lean` on `ShortestGap.lean` | 17:30:28–17:30:29 | three axioms lines |
| 3 | `lake build`, of record | 18:07:32–18:07:33 | `Build completed successfully (35 jobs).` only |

Before them the subagent compiled scratch copies with `lake env lean`, three attempts for the count module (the first,
started at 2026-12-09 16:49:11 GMT, failed with one error in `sum_range_one`) and two for the other. The repository
build names neither module, the root `TurmiteLean.lean` not importing the new directory; hence the explicit builds. In
the six runs of record and the repository build of record Lake compiled nothing: by modification times no file under
`.lake` was written during them, so every Lake job replayed earlier build products (items F3 and F4), in the
repository those of the subagent's Phase 1c (module files of 2026-12-09 17:30:18 GMT and 2026-12-09 17:30:28 GMT), in
the disposable checkout a copy of them. In the new driver's run of record Lake replayed both modules (output lines 193
and 221), and the driver then compiled each file anew with `lake env lean` (lines 241 and 257). The compilations of
the two modules after their last change are thus the subagent's Phase 1c builds and compiles, the driver's `lake env
lean` calls in its development run (2026-12-09 17:44:20–17:44:33 GMT) and its run of record (2026-12-09
18:06:34–18:06:42 GMT), and the session's serial build of the isolated snapshot (2026-12-09 17:33:18–17:36:07 GMT,
item D1).

### 7.2 The statements against the contracts

The session fixed the statements before the first brief in `targets_fixed.lean` (130 lines, 9,081 bytes, sha256
`e7e8ea8c918308027aac8169cfdc0af05b7f7396401d6a312ef5cc4be82ecbaf`), elaborated at 2026-12-09 16:22:27–16:22:31 GMT,
exit 0; by its audit the modules were placed at 2026-12-09 16:51:33 GMT and 2026-12-09 16:57:46 GMT. Its
`conform_orch.lean` has 29 examples, twenty-one of them in the commission's notation, C8 the binding one; first
written at 2026-12-09 16:30:52 GMT, it gave one error, in its own example C17, at its first run (2026-12-09 17:11:08
GMT); the session changed C17, C19 and C20 and nothing else, and the final version exited 0 on the Phase 1 and the
frozen bytes (2026-12-09 17:11:31–17:11:32 GMT and 2026-12-09 17:33:05–17:33:07 GMT). By its scripts the printed types
equal the targets, plainly and with proof terms, and so do the driver's captured signatures, which W11 pins byte for
byte. The session read both modules in full and each change as a diff and found no step it could not follow and no
extra hypothesis (items C1 to C7); it read inherited files, three of them in full, for statements, conventions and
citations, and checked no inherited proof by reading it (item C4'). Two later rounds changed docstrings only: in Phase
1b two sentences of `VisitCount.lean` found by the session (one its own inaccurate wording from the first brief), in
Phase 1c three sentences flagged by the subagent, reworded after checks by both parties.

The subagent's `conform.lean` has fourteen hand-written examples, (i) to (vii): the count law, the "In particular",
the two consequences, the three equivalences for a prescribed cell, the binding example, two with `FirstSinglePass u v
3` and four with the +2 slide or its negation as an unused hypothesis; and eight generated from `targets_fixed.lean`;
then `#check` and `#print axioms` for each theorem. Its first run (2026-12-09 17:01:02–17:01:03 GMT) failed with seven
`dependsOnNoncomputable` errors on its abbreviations; with a `noncomputable section` its runs at 2026-12-09
17:01:35–17:01:36 GMT, 2026-12-09 17:21:39–17:21:40 GMT and 2026-12-09 17:30:41–17:30:42 GMT exited 0, every example
accepted, each `#print axioms` giving the three axioms.

### 7.3 The focused driver

«Capture the elaborated signatures.»[C:46] «Inventory every new proof-module constant by defining module and exact
kernel identity, including private and generated names.»[C:46] «Compare against an independent inventory from the
compiled environment.»[C:46]

`KernelAudit.lean` lists each constant of the two modules with kernel identity and axioms; `TheoremStatements.lean`
prints the signatures; `check_outputs.py` scans the sources and checks the outputs (W1 to W11);
`expected_theorem_statements.txt`, Lean's output (2026-12-09 17:43:40–17:43:43 GMT), is W11's reference; the shell
script runs them into a fresh destination behind the model's guard. The subagent's `make_driver.py` made the four
program files from those of `scripts/plateau_south_support_side/` by 27 asserted replacements; the session accepted
every remaining difference (E1). The run of record (2026-12-09 18:06:34–18:06:42 GMT) exited 0 with
`verify_plateau_first_contact_visit_count: PASS`, its outputs equal to the development run's. Its inventory, by script
from its table and transcript: 64 theorems, 8 public, 28 private and 28 generated (14 under public, 14 under private
names); 42 in `VisitCount`, 22 in `ShortestGap`:

| # | kind | module | name | dependencies |
|---:|---|---|---|---|
| 0 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_exchanged_of_gap_three` | propext, Classical.choice, Quot.sound |
| 1 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_exchanged_of_gap_three._proof_1_1` | propext, Classical.choice, Quot.sound |
| 2 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_exchanged_of_gap_three._proof_1_2` | propext, Classical.choice, Quot.sound |
| 3 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_four_le_later_visits_of_not_exchanged` | propext, Classical.choice, Quot.sound |
| 4 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_four_le_later_visits_of_not_exchanged._proof_1_1` | propext, Classical.choice, Quot.sound |
| 5 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_counts_of_gap_four_of_not_exchanged` | propext, Classical.choice, Quot.sound |
| 6 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_counts_of_gap_four_of_not_exchanged._proof_1_1` | propext, Classical.choice, Quot.sound |
| 7 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_counts_of_gap_four_of_not_exchanged._proof_1_2` | propext, Classical.choice, Quot.sound |
| 8 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_counts_of_gap_four_of_not_exchanged._proof_1_3` | propext, Classical.choice, Quot.sound |
| 9 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_counts_of_gap_four_of_not_exchanged._proof_1_4` | propext, Classical.choice, Quot.sound |
| 10 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_counts_of_gap_four_of_not_exchanged._proof_1_5` | propext, Classical.choice, Quot.sound |
| 11 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_counts_of_gap_four_of_not_exchanged._proof_1_6` | propext, Classical.choice, Quot.sound |
| 12 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_counts_of_gap_four_of_not_exchanged._proof_1_7` | propext, Classical.choice, Quot.sound |
| 13 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_counts_of_gap_four_of_not_exchanged._proof_1_8` | propext, Classical.choice, Quot.sound |
| 14 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_counts_of_gap_four_of_not_exchanged._proof_1_9` | propext, Classical.choice, Quot.sound |
| 15 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_visits_mod_four` | propext, Classical.choice, Quot.sound |
| 16 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_visits_pos` | propext, Classical.choice, Quot.sound |
| 17 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_visits_pos._proof_1_1` | propext, Quot.sound |
| 18 | thm | VisitCount | `TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_visits_pos._proof_1_2` | propext, Classical.choice, Quot.sound |
| 19 | thm | ShortestGap | `TurmiteLean.Highways.PlateauFirstContactVisitCount.topRight_cell_not_shares_iff_onGamma_succ_succ` | propext, Classical.choice, Quot.sound |
| 20 | thm | ShortestGap | `TurmiteLean.Highways.PlateauFirstContactVisitCount.topRight_cell_onGamma_succ_xor_succ_succ` | propext, Classical.choice, Quot.sound |
| 21 | thm | ShortestGap | `TurmiteLean.Highways.PlateauFirstContactVisitCount.topRight_cell_shares_iff_onGamma_succ` | propext, Classical.choice, Quot.sound |
| 22 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.arcEntry_label_eq` | propext, Classical.choice, Quot.sound |
| 23 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.changeMask_of_sides_ne` | propext, Classical.choice, Quot.sound |
| 24 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.component_cell_unvisited` | propext, Classical.choice, Quot.sound |
| 25 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.component_tile_agree` | propext, Classical.choice, Quot.sound |
| 26 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.component_tile_agree._proof_1_1` | propext, Quot.sound |
| 27 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.component_tile_agree._proof_1_2` | propext, Classical.choice, Quot.sound |
| 28 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.connection_transfer` | propext, Classical.choice, Quot.sound |
| 29 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.flip_label_off_gamma` | propext, Classical.choice, Quot.sound |
| 30 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.history_label_succ` | propext, Classical.choice, Quot.sound |
| 31 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.onCompanion_of_onGamma_next` | propext, Classical.choice, Quot.sound |
| 32 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.onGamma_succ_of_shares` | propext, Classical.choice, Quot.sound |
| 33 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.onGamma_succ_of_shares._proof_1_1` | propext, Quot.sound |
| 34 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.onGamma_succ_of_shares._proof_1_2` | propext, Quot.sound |
| 35 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.onGamma_succ_or_succ_succ` | propext, Classical.choice, Quot.sound |
| 36 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.onGamma_succ_or_succ_succ._proof_1_1` | propext, Quot.sound |
| 37 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.onGamma_succ_xor_succ_succ` | propext, Classical.choice, Quot.sound |
| 38 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.onGamma_succ_xor_succ_succ._proof_1_1` | propext, Quot.sound |
| 39 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.shares_of_onGamma_succ` | propext, Classical.choice, Quot.sound |
| 40 | thm | ShortestGap | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.shares_of_onGamma_succ._proof_1_1` | propext, Classical.choice, Quot.sound |
| 41 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.increment_add` | propext |
| 42 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.later_visits_mod_four_of_parity` | propext, Classical.choice, Quot.sound |
| 43 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.later_visits_mod_four_of_parity._proof_1_1` | propext, Quot.sound |
| 44 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.later_visits_mod_four_of_parity._proof_1_2` | propext, Classical.choice, Quot.sound |
| 45 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.later_visits_mod_four_of_parity._proof_1_3` | propext, Classical.choice, Quot.sound |
| 46 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.mask_total_increment` | propext, Classical.choice, Quot.sound |
| 47 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.odd_after_unexchanged_single` | propext, Classical.choice, Quot.sound |
| 48 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.sum_range_eq_zero` | propext |
| 49 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.sum_range_one` | propext |
| 50 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.sum_range_split` | propext |
| 51 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.sum_range_succ` | propext |
| 52 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.sum_range_three` | propext |
| 53 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.sum_range_two` | propext |
| 54 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.support_side_later_lap` | propext, Classical.choice, Quot.sound |
| 55 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.symbol_after_laps` | propext, Classical.choice, Quot.sound |
| 56 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.symbol_at_contact` | propext, Classical.choice, Quot.sound |
| 57 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.symbol_succ` | propext, Classical.choice, Quot.sound |
| 58 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.term_le_sum_range` | propext, Quot.sound |
| 59 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.term_le_sum_range._proof_1_1` | propext, Quot.sound |
| 60 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.term_le_sum_range._proof_1_2` | propext, Quot.sound |
| 61 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.term_le_sum_range._proof_1_3` | propext, Quot.sound |
| 62 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.visitCount_le_one_of_odd` | propext, Classical.choice, Quot.sound |
| 63 | thm | VisitCount | `_private.TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount.0.TurmiteLean.Highways.PlateauFirstContactVisitCount.visitCount_le_one_of_odd._proof_1_1` | propext, Classical.choice, Quot.sound |

The kernel identities are in `focused/plateau_first_contact_visit_count_kernel_identities.txt` (trailer `end 64 167
12016`); every dependency is propext, Classical.choice or Quot.sound (W3: 46 rows all three, 11 propext and
Quot.sound, 7 propext). The fourteen auxiliaries under public names are not private names; W9 admits them by name
shape, and the session accepted them. «Exclude sorry, admit, new axioms, native_decide and unsafe proof
shortcuts.»[C:46] The scan refuses in a module, comments included, sorry, admit, axiom, native_decide, unsafe and
implemented_by and «nor any of #eval, #reduce, #compile, run_cmd, run_elab, run_meta, builtin_initialize and
set_option (plain substrings)»[M2:scripts/plateau_first_contact_visit_count/check_outputs.py:10-11], and in code the
attribute opener, declaration words and non-target public theorems; both modules pass (output line 258).

The subagent's 60 controls (`subagent/controls/results.txt`, described in `subagent/controls/manifest.tsv`): 46
checker runs, 45 of them on tampered copies, each required to fail and exiting 1 with the required rule first, and
one, C01, on the genuine copy of the development outputs, required to pass, exit 0; 12 scan runs (2 to pass, 7 to
fail, as required; 3 "report" items, exit 0) and 2 refused shell runs (exit 2, classes `exists` and `marker`). The
report items are passing scans of copies with a target made private, one per module (the checker refuses such outputs
by W10), and of a `VisitCount.lean` declaring a target name of the other module. The session's reading of the table
gave the same counts (E3); its own sample of the checker, written before it saw the driver, behaved as wanted in 68 of
71 cases, the three others being limits (E2): the scan passes a target's short name in a nested namespace and a copy
of `ShortestGap.lean` also declaring the first target's short name, and the checker passes a table row naming
`ShortestGap` as the first target's module, a public name carrying no module component.

### 7.4 The exporter and nanoda check

«From an isolated snapshot of the final sources, export the full dependency closure and check it with pinned nanoda
under the propext, Classical.choice and Quot.sound policy.»[C:46] «Include the valid, ill-typed, forbidden-axiom and
public-target proof-body mutation controls.»[C:46] «Record actual commands, statuses, source/export hashes and a
manifest.»[C:46]

By the session's figures (items D1 to D7), the session ran the check itself, one process at a time, on the frozen
modules while the subagent was idle (2026-12-09 17:33:18–17:36:07 GMT, every step exit 0). Its isolated snapshot of
186 modules (the two new ones and 184 of the import closure of `ShortestGap`, the closed
`TurmiteLean.Parity.ReplayTraversal` among them, displayed by no tool call of the session) was built serially from
fresh; its inventory from the fresh objects has 64 theorems, all export roots. The pinned lean4export wrote 27,440,370
bytes (sha256 `5b47d0827130c26d2957cca4f40ea53c2718054e6320cf6bb4e133a24e937831`), exactly the closure of the roots,
with only the three axioms; the pinned nanoda, permitted exactly those, printed `Checked 3605 declarations with no
errors` (exit 0), and the reviewed comparator matched the 3,605 records. Valid, ill-typed and forbidden-axiom fixtures
exited 0, 101 and 1, and a mutation of each public theorem (its statement as its body) exited 101. Roots, inventory
and driver transcript hold the same 64 names, with equal module and kind in every row; the compiled module files of
the repository and of the fresh build hold identical constants (42 of 42, 22 of 22). The tools are pinned against the
manifests under `docs/m6_nanoda_audit_record_evidence/`. The check is independent of Lean's kernel in implementation;
it is not independent of the session, which ran it, nor a third party's. The session's inventory reads none of the
subagent's files; the subagent's Phase 1 inventory (finished at 2026-12-09 17:02:22 GMT) predates the session's first
export run (2026-12-09 17:11:58 GMT), while its later inventories and the driver's followed the session's message of
2026-12-09 17:16:46 GMT, which gave the session's counts.

### 7.5 The five inherited drivers

The commission's paragraph, by script:

> «Run the five inherited drivers serially in fresh destinations outside all archives. For scripts/verify_parity.sh use a fresh ordinary directory under docs/ in a disposable checkout, with a name that does not end in _evidence. Compare first, then copy the results into the new milestone evidence. Run the four focused drivers in scripts/plateau_slide_failure/, scripts/plateau_top_right_cell/, scripts/plateau_lower_row_separation/ and scripts/plateau_south_support_side/ in separate fresh scratch destinations. Compare their five outputs each and the parity verifier’s fourteen with the corresponding baseline blobs in docs/m2_south_support_side_shared_base_curve_evidence/ at focused_f2_f3/, focused_top_right_cell/, focused_lower_row_separation/, focused/ and the root respectively.»[C:48]

| script | start–end (GMT, 2026-12-09) | exit | last line | lines |
|---|---|---|---|---|
| `scripts/verify_parity.sh` | 17:59:08–18:02:44 | 0 | `verify_parity: PASS` | 1,182 |
| `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` | 18:04:25–18:04:39 | 0 | `verify_plateau_slide_failure: PASS` | 308 |
| `scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` | 18:05:05–18:05:17 | 0 | `verify_plateau_top_right_cell: PASS` | 200 |
| `scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh` | 18:05:37–18:05:46 | 0 | `verify_plateau_lower_row_separation: PASS` | 206 |
| `scripts/plateau_south_support_side/verify_plateau_south_support_side.sh` | 18:06:06–18:06:14 | 0 | `verify_plateau_south_support_side: PASS` | 219 |

The subagent ran each script once, serially, in the background with `nice -n 19` (item F5); no output line holds
warning or error. By the subagent's comparison (2026-12-09 18:03:42–18:06:27 GMT) and the session's (F1, F2), the
fourteen and the four times five outputs are byte-identical to the blobs of 91357a8b and the working-tree files under
`docs/m2_south_support_side_shared_base_curve_evidence/` at its root, `focused_f2_f3/`, `focused_top_right_cell/`,
`focused_lower_row_separation/` and `focused/`, and the verifier's output equals the earlier
`verify_parity_output.txt`. The session's script made the disposable checkout (2026-12-09 17:55:05–17:55:13 GMT)
outside the repository: a local clone at 91357a8b, the eight new files copied in, then a copy of the repository's
`.lake/build`; it holds none of the author's untracked files, and the verifier's destination did not exist before run
1 (the subagent's check, 2026-12-09 17:58:47–17:58:49 GMT). Because the build directory was copied, Lake built nothing
in run 1 and replayed everything: in its captured output 32 lines say `Replayed` and none says `Built`. Its kernel
checks are the verifier's own explicit compilations (258 `Compiled` lines) and its audit drivers. By modification
times (item F4), run 1 wrote in the checkout, outside `.git` and `.lake`, only its fourteen outputs and the six
tracked `scripts/*/TheoremStatements.lean`, unchanged, and nothing under its `.lake`; and, by modification times too,
neither run 1 nor the later runs and the build wrote a file in the repository outside `.git`. The comparisons came
before any copy was staged; the outputs are placed as byte copies with their digests. The new theorems' own evidence,
`focused/` with `focused_run/` and the session's `nanoda/`, is named apart from the inherited runs.

## 8. Preservation

Before any change the session hashed three baseline lists (2026-12-09 16:15:13–16:15:19 GMT): the 10,510 tracked files
(the 826 Lean sources and the 1,321 paths under `docs/m6_*` among them), the 9,778 tracked files of the 114 evidence
and archive directories under `docs`, and the author's 1,514 untracked files, by count and digest only: «Recheck the
private baseline by the established content-list method and report only its count and SHA-256, expected 1,514 and
e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c.»[C:50] The commission's totals: «Preserve all 10,510
inherited paths, including all 826 Lean sources, frozen M6, 1,321 paths under docs/m6_* and the 9,778 files in 114
existing archive directories.»[C:50] «Add no path inside an inherited archive.»[C:50] The session's nine state checks
up to this version (2026-12-09 16:27:39 GMT, 2026-12-09 17:15:45 GMT, 2026-12-09 17:36:21 GMT, 2026-12-09 17:54:29
GMT, 2026-12-09 18:14:54 GMT, 2026-12-09 19:12:05 GMT, 2026-12-09 19:49:25 GMT, 2026-12-09 20:36:21 GMT and 2026-12-09
21:00:19 GMT; items G, G', G'', G''' and G4) found the three lists unchanged and nothing staged, with 18, 19, 19, 20,
20, 20, 20, 20 and 20 status entries; the subagent's five `shasum -c` runs (in its state checks ending at 2026-12-09
17:03:26 GMT, 2026-12-09 17:22:23 GMT, 2026-12-09 17:31:14 GMT and 2026-12-09 17:48:07 GMT, and at 2026-12-09
18:08:01–18:08:05 GMT) found all 10,510 files unchanged. New: the record, the two modules, the five driver files, the
evidence folder and this report. The comparison of the commit's tree with its parent by path, mode and blob follows
the commit: it is the session's check, reported to the author, and cannot be in this report; the last recheck of the
private baseline before the commit is in the evidence folder's `orchestrator_checks/`.

## 9. Limits, failures and unverified claims

(a) The commission's obligations. Preamble: both parties read `AGENTS.md` (the session's reading is item A2'); the
session verified the baseline and started the branch (section 2). Section 1: the count law and both consequences, as
public theorems (sections 3 and 4). Section 2: the equivalence, the complementary statement and the alternatives,
without the excluded hypotheses (sections 3 and 5). Section 3: the new module directory, the record, this report and
the evidence folder; builds, examples, signatures, inventories, the nanoda check, the exclusions and the inherited
drivers (section 7); the commit and the tree comparison follow this report (section 8). Last paragraph: no base-anchor
or terminal audit, no stage evaluation ((f)), and no empirical run, replay, simulation, Golly, M5 work or Addendum 4
is part of the milestone; by the session's audits of Phases 1 to 6b (items H', H'', H''' and H4) no command of the
subagent named a protected location or mutated git. Met in another form than the commission's words: the driver
directory under `scripts/` counted among the "focused evidence" (the session's reading); the disposable checkout as a
clone with the new files copied in and a copied build directory; S(y) and Shares written out without definitions; six
private helpers of `SharedBaseCurve.lean` proved again. Open: «The full strict-gap question stays open.»[C:16]

(b) The driver audits only the 64 constants of the two new modules; it reads one environment under one toolchain; W9
tests the shape of names only; the scan is lexical, passing a target's short name in either module or a nested
namespace and a module whose target is made private; W11 compares with a file that Lean produced in this milestone,
not with the contracts; and «nothing but that exclusive mkdir protects
against»[M2:scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh:76] a change of the
file system between the guard's lookups and that `mkdir`. The session's three limits are in 7.3.

(c) The nanoda check is the orchestrating session's: independent of Lean's kernel in implementation, not of the
session (7.4).

(d) Every failure, breach and correction in the subagent's logs, Phases 1 to 6c up to this version, with the session's
record stamps where its audits give them:

| phase | clock (GMT, 2026-12-09) | event |
|---|---|---|
| 1 | logged 16:45:51 (stamp 16:45:43) | a loop of single-file greps ended with exit status 1, its last grep finding no match; not rerun |
| 1 | logged 16:49:06 (stamp 16:48:59) | breach of the one-call rule: one message held two Edit calls on the scratch count module |
| 1 | started 16:49:11 | the first compile attempt of the scratch count module failed with one error in `sum_range_one`; fixed in the second |
| 1 | 17:01:02–17:01:03 | the first conformance run failed with seven `dependsOnNoncomputable` errors; rerun after a fix |
| 1 | logged 17:04:08 | breach: the step-0 command of 16:28:50 displayed `lean-toolchain`, which the reading list did not include |
| 1 | logged 17:04:08 | possible breach: three commands each ran several single-file greps |
| 1 | logged 17:04:43 | correction: three times in a conduct entry had been estimates |
| 1 | logged 17:07:09 | correction: three background commands, not four |
| 1b | logged 17:21:03 | breach: one Bash command before a completion notice (the build had ended at 17:20:31) |
| 1b | logged 17:22:38 | notes: an estimated time in the step log; a garbled time clause and an unchecked line citation in the Phase 1 hand-back |
| 1c | logged 17:29:51 (stamp 17:29:24) | the Edit tool's read-first precondition rejected one Edit; the file was read and the Edit repeated |
| 1c | logged 17:31:51 | correction of the Phase 1b hand-back: the offsets sentence stood at lines 86 to 87 |
| 2 | 17:44:05 | a loop of `diff` commands failed, zsh not splitting a parameter; its empty output is kept; redone with four commands |
| 2 | Hand-back 2 | correction: the step log's "58 controls" are 57 prepared controls and C13, C15 and C16, 60 invocations |
| 3 | logged 18:02:55 (mark 17:59:30) | context compaction between the launch of run 1 and its notice |
| 3 | logged 18:07:30 | correction: a display label said "two appended lines" for one appended line |
| 4 | logged 18:31:30 | breach of the one-call rule: one message held two read-only Bash greps, each over one named file |
| 4 | logged 18:48:51 | breach of the one-call rule: one message held two Edit calls on the scratch template of this report |
| 4 | logged 18:48:51 | correction: a clock line of 18:32:20 counted 22 grepped files where there were 23 |
| 4 | logged 18:49:30 | breach of the rule that a time is written only from a displayed output: two times typed into the template of this report before they were displayed, one of them wrong; both replaced by logged times before any version was generated |
| 4 | logged 19:03:05 | breach of the one-call rule: one message held two Edit calls on the scratch template of this report |
| 4 | logged 19:03:40 | correction of the report generator: its line wrapping could begin a continuation line with a Markdown list marker (seen in the sixth try); fixed before the seventh |
| 4 | logged 19:04:59 | correction of the claims script: a time range had been searched as one token; ranges are now split |
| 5 | logged 19:42:05 | correction of the name-check script of the reading of the session's texts: names written relative to a folder of their text were not resolved; rerun |
| 6 | logged 20:06:27 | deviation: the phase's first command (20:06:09) wrote two digest files at the top of the scratch folder, not in the folder that the brief names |
| 6 | logged 20:10:53 (mark 20:08:26) | context compaction while the session's texts were being read; the rules and the brief were read again before the next command |
| 6 | logged 20:11:06 | possible deviation: the phase's first call was the digest check of its inputs, where the session's message asked for the brief to be read first |
| 6 | logged 20:11:06 | possible deviation: the status outputs went to the private folder of rule 4, not to the phase's folder |
| 6 | logged 20:32:12 | possible breach: the log text appended by three commands names a repository path in relative form (the session's audit counts two, item H''') |
| 6 | logged 20:32:12 | possible breach: the log text of one command quotes a change-directory command of the verifier script, as text, not executed |
| 6 | logged 20:32:12 | possible deviation: three lines of the steps log note what checks showed, among them the line numbers of three errors in the report's second version |
| 6b | logged 20:43:32 | failure: the step-0 command (20:43:22) called a display program by a path that does not exist; the digest file had been written and was shown by the next command |
| 6b | logged 20:56:51 (steps log) | correction: the left-out list of the second staging tree had omitted one scratch file, the digests of the Phase 4 state check, neither placed nor listed; listed in the third tree's |
| 6b | logged 20:58:25 (stamp 20:44:00) | breach of the one-call rule: one message held three Read calls on the report's second version; noticed after the third version was generated |

Counts, by party. Messages with more than one tool call: 5 by the subagent's logs (one in Phase 1, three in Phase 4,
one in Phase 6b, none in Phases 5, 6 and 6c up to this version) and 5 by the session's audits of Phases 1 to 6b (items
H', H'', H''' and H4: one in Phase 1, three in Phase 4, one in Phase 6b). Commands with a second `cd`: 0 by both; one
command of Phase 6 quotes one in its log text (the subagent's logs). Commands with a relative repository path, by the
subagent's logs: none in Phases 1 to 2, 4, 5, 6b and 6c up to this version; in Phase 3 the five focused launches (the
brief's stated exceptions), run 1's destination (relative to the checkout, as prescribed), six commands with git
object names `91357a8b…:docs/…` and the `shasum -c` of the baseline list, log texts described but not counted; in
Phase 6 three log-text entries. By the session's audits: 1 in Phase 1 (a log-text entry, 2026-12-09 17:04:31 GMT), 1
in Phase 2 (a log-text entry, 2026-12-09 17:48:15 GMT), 8 in Phase 3 (run 1, the five launches and log-text entries of
2026-12-09 18:04:20 GMT and 2026-12-09 18:09:31 GMT), none in Phases 1b, 1c, 4 and 5, 2 in Phase 6 (log-text entries
of 2026-12-09 20:17:04 GMT and 2026-12-09 20:28:51 GMT; the third that the subagent counts names `docs/` bare, which
the audit's pattern does not match), none in Phase 6b (item H4); its test matches no object name and not the `shasum
-c`. So the session counts log-text entries, which the subagent's logs counted only in Phase 6, and the subagent
counts the object names and the baseline list. The session's failures list, `process/my_failures.txt`, held 44 items
in its version of Phase 6c (item J4).

The report's first version was changed on the session's fifteen findings. The second held three errors, found by the
subagent in Phase 6 after the session's reading found none; the material one, a section-6 sentence, could be read as
saying that the theorem proves that no such cell or pair exists. The subagent's re-reading in Phase 6b corrected six
further inaccuracies. The third did not yet list the Phase 6b message with three Read calls. The evidence folder's
`subagent/report/` holds the three earlier versions and the differences between consecutive versions.

(e) Neither party checked an inherited proof by reading it; inherited proofs are kernel-checked through the builds and
re-checked by nanoda as dependencies. The subagent's logs record which files it read: in Phase 1 the Lean files named
in its first brief, among them `SharedBaseCurve.lean`, which holds `onGamma_next_lap` and the six helpers that
`ShortestGap.lean` copies (byte-identical to their models by the session's script), in Phase 4 the declaration lines
it cites, and in Phase 6b, by one grep, lines 52 to 62 and 159 to 164 of
`TurmiteLean/Highways/PlateauFirstContact/Contact.lean`, which hold the definitions of `SinglePass` and
`FirstSinglePass` and the statement and proof of `firstSinglePass_lt`. The session read inherited files, three of them
in full, for statements, conventions and citations (item C4'). Neither party saw the cited review. Executable
behaviour was not examined.

(f) «No stage evaluation anywhere, including scratch, #eval or #reduce.»[C:52] The subagent's scans of the modules
(Phases 1, 1b and 1c) found no refused token and listed 24 lines of `VisitCount.lean` and 12 of `ShortestGap.lean`
with a tactic word; by the subagent's reading none has a goal with a numeral index or time of a lap, field, visit
count, return time, walk, footprint, tiling, history label or counter. Its index check (Phase 1c) found no bare
numeral among the stage indices (19 distinct `lapIter` arguments in `VisitCount.lean`; history labels at u and v
only). Its conformance and inventory files hold no `#eval` or `#reduce` (its grep at 2026-12-09 18:36:14 GMT); the
inventory file, like `KernelAudit.lean`, reads the environment with `run_cmd`. By the session's figures its Lean
processes ran no `#eval`, `#reduce` or stage evaluation; six scratch copies of its checker sample hold such a line,
read only by the checker's text scan, which refused each.

## 10. Evidence map

- `docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md`: the commission.
- `TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean` and
  `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean`: the modules.
- `scripts/plateau_first_contact_visit_count/`: the focused driver.
- `docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence/`: the verifier's fourteen outputs at its root,
  with `verify_parity_output.txt` and `parity_run/`; `focused_f2_f3/`, `focused_top_right_cell/`,
  `focused_lower_row_separation/` and `focused_south_support_side/`, each with its `_run/` folder; `focused/` and
  `focused_run/` (the new driver); `repository_build_run/`; the session's `nanoda/`, `orchestrator_checks/` and
  `process/`; the subagent's `subagent/`; a README and a manifest.

To re-run the checks, each into a NEW destination, as the runs of record did but without `nice -n 19`: the first
command in a disposable checkout, from its root or with the checkout's script path as run 1 was started, its
destination an ordinary directory under that checkout's `docs/` whose name does not end in `_evidence`; the five
others from the repository root, each into a destination outside every evidence folder:

```
EVIDENCE=docs/<new folder> sh scripts/verify_parity.sh
EVIDENCE=<new destination> sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh
EVIDENCE=<new destination> sh scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh
EVIDENCE=<new destination> sh scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh
EVIDENCE=<new destination> sh scripts/plateau_south_support_side/verify_plateau_south_support_side.sh
EVIDENCE=<new destination> sh scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh
```
