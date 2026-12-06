# M2: lower-row separation, the support side of a first-contact cell, and the equality case v = u + ρ + 2

Quotations followed by a tag are verbatim: [M2:path:n] is line n of that repository file (n-m: lines n to m, joined
by single spaces) in the tree of this milestone's commit, whose parent is 487ffcd1; [C:n] is line n of the verbatim
record of the commission. Times are UTC (= GMT) on 2026-12-06.

## 1. Status

Two public theorems of the new module `TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell` are
kernel-checked by the pinned Lean (leanprover/lean4:v4.34.1): `topRight_cell_not_connected_lower_support`, the
lower-row separation, and `singlePass_support_side`, which supplies a support side at every first-contact cell from
the mask conjunct of `SinglePass`. With the existing public `topRight_cell_ne_first_contact` the first of them
proves the commission's contract, which does not need the second; the orchestrating session checked this in a Lean
example that it wrote in the commission's notation before the module existed. Both theorems are conditional on
their hypotheses and say nothing about whether a pair of returns with those hypotheses exists. The corollary of
section 5 is a paper deduction, conditional on v = u + ρ + 2 and on the earlier paper premise δ(q★) = 1; it is not
kernel-checked. Open, in the commission's words:

> `Existence of an actual pair, sharing for a prescribed upper contact, and the general same-side case remain open. The argument supplies no base anchor, terminal-pair exclusion or identification c★ = x.`[C:43]

The parent audit is unchanged, and section 6 gives two replacement passages for it. The work is one local commit on
the branch `lean/m2-lower-row-separation-equality-case-2026-12-06`.

## 2. Starting point

The baseline is commit `487ffcd11f38bab625d25d65bd7c666d5d6701fd`, whose sole parent is
`7a95453df0f53d9198a1a13a4c63502d37d3c60f`; `lean-toolchain` reads `leanprover/lean4:v4.34.1`, and the subagent's
`lake env lean --version` (11:54:11) printed
`Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`. Before
any change the orchestrating session displayed that HEAD with 17 status entries (all untracked), nothing staged and
9,510 tracked files, and created the branch `lean/m2-lower-row-separation-equality-case-2026-12-06` at that commit
(reflog time 11:44:10). The commission's source is `docs/m2_top_right_first_contact_shared_base_curve_audit.md`
("the parent audit"). The commission (53 lines, 8,050 bytes, sha256
`8d37eba13a7b9fcf3960ff58994a81fca9d30da922db25331bee61bc16170bdd`) is recorded verbatim in
`docs/m2_lower_row_separation_equality_case_instruction_verbatim.md`, placed by the session (62 lines: a 9-line
header and the commission; 12,447 bytes).

The source snapshot of this milestone is six new files, the module and the five files of the focused driver:

| path | lines | bytes | sha256 |
|---|---|---|---|
| `TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean` | 164 | 12445 | `b22d39e34bb106c2319cf2d593f03914e8ced3af2d47efeabc820d6be6d857df` |
| `scripts/plateau_lower_row_separation/KernelAudit.lean` | 81 | 5454 | `9da54d28c4c18aea6ca328f4a7cbd765deb85cd474b499ba1a95abcfa6a10f31` |
| `scripts/plateau_lower_row_separation/TheoremStatements.lean` | 7 | 514 | `e2276e17c5d08357d9dc9d995556130cee290e5d8f1ed9455cb77f8888f08305` |
| `scripts/plateau_lower_row_separation/check_outputs.py` | 527 | 29277 | `fbaf252c42816e3a7daf3ceba1400fb11c8ffe9d8a426b8fc83c86f781ca939f` |
| `scripts/plateau_lower_row_separation/expected_theorem_statements.txt` | 43 | 2879 | `4981a0b6644f0e9155545b2ead58384c76c7b293e08bbb1a86862904c2206db8` |
| `scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh` | 510 | 35046 | `aeb95456f14cd8c222e696bcbfe5f03beee11e8977074831d49841925bf5011a` |

No existing file was changed (section 8).

## 3. The theorems and the contract

Both theorems are in `TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean`, namespace
`TurmiteLean.Highways.PlateauLowerRowSeparation`.

- `topRight_cell_not_connected_lower_support`. Hypotheses, in order: `(u v : Nat)`, `u % 2 = 1`, `v % 2 = 1`,
  `u < v`, `BlankReturnDataEq u v`, `(c : Cell)`, the three conjuncts of TopRight for c over F, `(y : Cell)`,
  `y.2 ≤ -1`, `(b : Side)`, `labelDifference u v ⟨y, b⟩ = 1`, `(s : Side)`. Conclusion:
  `¬ (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, s⟩ ⟨y, b⟩`.
- `singlePass_support_side`. Hypotheses: `(u v ρ : Nat)`, `(y : Cell)`, `SinglePass u v ρ y`. Conclusion:
  `∃ b : Side, labelDifference u v ⟨y, b⟩ = 1`.

Their elaborated statements as Lean prints them (fully qualified names; proof terms printed under
`set_option pp.proofs true`), copied by script from the run of record's captured file, which equals the driver's
`expected_theorem_statements.txt` byte for byte:

Verbatim from [M2:scripts/plateau_lower_row_separation/expected_theorem_statements.txt:1-43]:

```text
TurmiteLean.Highways.PlateauLowerRowSeparation.topRight_cell_not_connected_lower_support : ∀ (u v : Nat),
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
              ∀ (y : TurmiteLean.Cell),
                y.snd ≤ -1 →
                  ∀ (b : TurmiteLean.Side),
                    TurmiteLean.Highways.PlateauSeparation.labelDifference u v { cell := y, side := b } = 1 →
                      ∀ (s : TurmiteLean.Side),
                        ¬(TurmiteLean.Parity.tiling
                                (TurmiteLean.Parity.lapIter u TurmiteLean.Parity.blank)).CurveConnected
                            { cell := c, side := s } { cell := y, side := b }
TurmiteLean.Highways.PlateauLowerRowSeparation.singlePass_support_side : ∀ (u v ρ : Nat) (y : TurmiteLean.Cell),
  TurmiteLean.Highways.PlateauFirstContact.SinglePass u v ρ y →
    ∃ b, TurmiteLean.Highways.PlateauSeparation.labelDifference u v { cell := y, side := b } = 1
```

The commission's notation, which the statements write out:

> `Write t(i) for returnTime Parity.blank blank_blockAligned.finiteRotorSupport i, F for walkFootprint Parity.blank (t u) (t v), Tᵢ for tiling (lapIter i Parity.blank), and δ for labelDifference u v.`[C:16]

F is the half-open footprint of the times t(u), …, t(v) − 1, and TopRight F c abbreviates
`c ∈ F ∧ (∀ d ∈ F, d.2 ≤ c.2) ∧ (∀ d ∈ F, d.2 = c.2 → d.1 ≤ c.1).`[C:18] The contract:

Verbatim from [C:22-27]:

```text
  ∃ c★ : Cell, TopRight F c★ ∧
    departureCount Parity.blank (t u) (t v - t u) c★ = 1 ∧
    (∀ y : Cell, SinglePass u v ρ y → c★ ≠ y) ∧
    (∀ y : Cell, SinglePass u v ρ y → y.2 ≤ -1 →
      ∀ b : Side, δ ⟨y, b⟩ = 1 →
      ∀ s : Side, ¬ Tᵤ.CurveConnected ⟨c★, s⟩ ⟨y, b⟩).
```

The existing `topRight_cell_ne_first_contact` supplies, for odd u < v with `BlankReturnDataEq u v` and
`FirstSinglePass u v ρ`, one c★ with the first three conjuncts; `topRight_cell_not_connected_lower_support`, applied
to that same c★ and its TopRight conjunction, gives the fourth for every first-contact y in a row ≤ −1, without
using SinglePass. The commission's sentences, one by one:

- `Choose c★ once, before y, b and s. A public theorem for a prescribed top-right cell is equally suitable.`[C:29]
  The theorem is stated for a prescribed top-right cell, chosen before y, b and s: the session's decision.
- `Use every support side b at y and every side s at c★. Include rows y.2 = −1 and c★.2 = 0.`[C:29]
  It quantifies over every side b with label difference 1 and every side s; y.2 ≤ −1 includes the row −1, and
  nothing restricts the row of c★ (a session example closes c★.2 = 0 with y.2 = −1, 7.2).
- `Show how SinglePass supplies some support side at y from its mask conjunct.`[C:29] The second public theorem;
  the commission says `Publish a theorem`[C:20], so a second one is the session's decision.
- `The proof applies uniformly in ρ, including ρ = 4, and requires no failed slide or support hypothesis at c★.`[C:29]
  The first theorem has no ρ, no FirstSinglePass, no SinglePass and no hypothesis on a side of c★; session
  examples close the contract at ρ = 4 and with the unused hypotheses 4 ≤ ρ and
  ¬ BlankReturnDataEq (u + 2) (v + 2).

The proof uses the row maximum only; the statement keeps all three conjuncts of TopRight, as the contract has them.

## 4. Proof

The proof of the first theorem follows the commission's proof paragraph sentence by sentence. Lines are those of the
module; each inherited declaration is cited at the first line of its statement.

> `The fourth conjunct of blank_returns_classification (Parity/ReflectionReturns.lean) makes δ zero on every component meeting the mirror line.`[C:31] `Apply this at ⟨y,b⟩.`[C:31]

The private helper at lines 90–96 obtains the three equalities of the data with `blankReturnDataEq_iff`
(TurmiteLean/Parity/ReturnDataBridge.lean:64) at line 94, takes the fourth conjunct of
`blank_returns_classification` (TurmiteLean/Parity/ReflectionReturns.lean:162, the conjunct at lines 174–175) at
line 95 and contradicts δ = 1 with `parity_one_ne_zero` (TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:62)
at line 96; lines 136–137 apply it at ⟨y, b⟩.

> `Use aboveLine_iff_of_connected_not_meetsLine (Parity/SymmetricPair.lean), orienting the connection from that half-edge.`[C:31]

Line 141 turns the connection round with `connected_symm` (TurmiteLean/AlternatingGraph.lean:63); lines 139–141
apply `aboveLine_iff_of_connected_not_meetsLine` (TurmiteLean/Parity/SymmetricPair.lean:92) with p = ⟨y, b⟩.

`AboveLine reads 0 ≤ p.cell.2.`[C:31] The definition,
`def AboveLine (p : LatticeHalfEdge) : Prop := 0 ≤ p.cell.2`[M2:TurmiteLean/Parity/AxisEdges.lean:219], is
used at line 147 only: `hside.mp hrow` takes `hrow`, of type `(0 : Int) ≤ c.2` (line 145), as `AboveLine ⟨c, s⟩`
and gives `0 ≤ y.2` for `AboveLine ⟨y, b⟩`, both by definitional unfolding.

> `Derive (0,0) ∈ F by taking the time t(u), using returnTime_lt_of_lt, atOrigin_W_returnTime and cell_mem_walkFootprint.`[C:31]

The private helper at lines 99–112 does this: `returnTime_lt_of_lt` (TurmiteLean/Parity/BoundedReturns.lean:72) at
lines 103–105, `cell_mem_walkFootprint` (TurmiteLean/Parity/NonRepetition.lean:73) at the time t(u) at lines
106–109, `atOrigin_W_returnTime` (TurmiteLean/Parity/Returns.lean:225) with `AtOrigin`
(TurmiteLean/Parity/Walker.lean:81) at lines 110–111; line 143 uses it.

`The row maximum then gives 0 ≤ c★.2.`[C:31] Line 145 reads the second conjunct of the TopRight hypothesis at the
cell (0, 0); line 147 then gives 0 ≤ y.2, and the `omega` at line 148 closes the contradiction with y.2 ≤ −1.

`The earlier paper identification of c★’s support arc is unnecessary here.`[C:31] The module uses no support
hypothesis and no hypothesis on a side of c★.

The private helpers are `not_meetsLine_of_labelDifference_eq_one` (the first quoted step) and
`origin_mem_walkFootprint` (the fourth). Lean generated one auxiliary theorem,
`topRight_cell_not_connected_lower_support._proof_1_1`, from the `omega` at line 148 (y.2 ≤ −1 and 0 ≤ y.2 give
False); its name is not private. The second theorem (lines 153–159) restates the mask conjunct `hy.1` as the
inequality of the label differences at the two entry sides of y (lines 155–156); `parity_eq_one_of_ne`
(TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:54) gives a side with label difference 1 (line 157). The proof
does not depart from the commission's route.

## 5. The shared-curve corollary in the equality case v = u + ρ + 2 (paper only)

Nothing in this section is kernel-checked except the two places marked KC, both citing
`topRight_cell_not_connected_lower_support`.

Status, per step: KC, kernel-checked by the pinned Lean in this milestone; KT, an existing Lean declaration whose
statement was read (its proof is not re-checked here; private where said); EP, an earlier report's paper deduction,
never called proved; NP, a new paper deduction, never called proved. "The note" is
`docs/m2_rho_ge_four_audit_corrections_note.md`. Notation: σ_k = lapIter k Parity.blank, T_k = tiling σ_k, Γ_k its
origin curve (OnGamma, Lap.lean:27), vc_k = visitCount σ_k, h_k = historyParity Parity.blank blank_blockAligned k,
M = returnMask u v, δ = labelDifference u v (so δ q = h_u q + h_v q); a first-contact cell is a cell y with
SinglePass u v ρ y, a support half-edge a half-edge q with δ q = 1.

### 5.1 Statement

(H=): `Fix an admissible pair as above, set r = u + ρ and assume v = r + 2.`[C:35] "As above" is the commission's
section 1: u % 2 = 1, v % 2 = 1, u < v, BlankReturnDataEq u v and FirstSinglePass u v ρ.

c★ is the cell that topRight_cell_ne_first_contact (KT) chooses at this pair before any y, the cell to which the
contract applies the module's first theorem. TopRight F fixes it (NP: two such cells have equal rows by the row
maxima, then equal columns), so it is the note's cell:

> `Let c★ be the top-right cell of the footprint of [t_u, t_v)`[M2:docs/m2_rho_ge_four_audit_corrections_note.md:15]

q★ = ⟨c★, Side.south⟩. C★ is the set of half-edges p with (tiling σ_u).CurveConnected q★ p: the class of q★ for
`Equivalence T.CurveConnected`[M2:TurmiteLean/TilingConnectivity.lean:18], that is (tiling σ_u).curveComponent q★
(line 20). A cell z is incident to C★ if ⟨z, s⟩ ∈ C★ for some side s.

Conclusion, as displayed:

> `∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ δ ⟨y,b⟩ = 1 ∧ Tᵤ.CurveConnected q★ ⟨y,b⟩.`[C:37-38]

Status: NP, conditional on (H=) and on the EP premise P★ (step 0). No pair satisfying (H=) is exhibited or excluded.

### 5.2 Declarations and steps

Declarations read (path and first line; the hypotheses the statement has):
- topRight_cell_ne_first_contact, TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:262 (KT; private
  lemmas in its proof): odd u and v, u < v, BlankReturnDataEq u v, FirstSinglePass u v ρ.
- topRight_cell_not_connected_lower_support, TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean:121
  (KC): odd u and v, u < v, BlankReturnDataEq u v, c top-right, y.2 ≤ -1, labelDifference u v ⟨y, b⟩ = 1; any s.
- TurmiteLean/Highways/PlateauSeparation/Shadow.lean: labelDifference (51) and returnMask (55), definitions;
  labelDifference_admissible (59): odd i and j, BlankReturnDataEq i j.
- TurmiteLean/Parity/AdmissibleChange.lean: the field arc_constant (67); changeMask (78), a definition;
  AdmissibleChange.constant_on_connected (146): an admissible δ and a T-connection.
- TurmiteLean/Highways/PlateauFirstContact/Bounds.lean: parity_one_ne_zero (62), none;
  historyParity_blank_const_off_gamma (69): only p off Γ_{i+m} for every m < n; labelDifference_zero_on_gamma
  (93) and gap_bound_parity (143): odd i and j, BlankReturnDataEq i j, FirstSinglePass i j τ (the latter also
  i < j). parity_double (TurmiteLean/Parity/Propagation.lean:30): none.
- TurmiteLean/Highways/PlateauFirstContact/Contact.lean: SinglePass (52), a definition; firstSinglePass_three_le
  (168): odd i and j, BlankReturnDataEq i j, FirstSinglePass i j τ. StoppedShadow.lean in the same folder:
  zero_below (97) and mask_positive_iff_singlePass (151): the same four.
- TurmiteLean/Parity/Companions.lean: AttachedAt (30), OnCompanion (34) and GammaCell (38), definitions;
  gammaCell_iff (43): none; onGamma_lap_confined (93): only
  `(h : OnGamma (lapSymbols σ) p) :`[M2:TurmiteLean/Parity/Companions.lean:93].
- TurmiteLean/Parity/Lap.lean: onGamma_mate (49), none; tiling_lap_of_not (143): ¬ Exchanged σ x;
  not_exchanged_of_zero (176): visitCount σ x = 0. lapIter_succ' (TurmiteLean/Parity/Returns.lean:112): none.
- connected_iff_of_agree (TurmiteLean/Parity/ContactPersistence.lean:47): only its premise
  `(h : ∀ q, T.CurveConnected p q → T' q.cell = T q.cell)`[M2:TurmiteLean/Parity/ContactPersistence.lean:48];
  curve_equivalence (TurmiteLean/TilingConnectivity.lean:18): none.
- TurmiteLean/Parity/Symbols.lean: arcEntry_mem (103), none; arcEntry_pair (119): two sides of a tile that are
  neither equal nor mates in it.

In quoted Lean lines below, x and u name bound variables of the quoted declaration (a cell and a side), not a
selected cell and not the return u.

0. **P★: δ q★ = 1.** EP, the note's §1, which the commission cites: c★ ∈ M, its line 25,
   `(EP: M6, C3, line 187; EP, audit, line 36)`[M2:docs/m2_rho_ge_four_audit_corrections_note.md:25]; the support
   arc of c★ is the south–west arc of its tile in T_u = T_v, line 26,
   `(EP, audit, line 37)`[M2:docs/m2_rho_ge_four_audit_corrections_note.md:26];
   `Fix q★ on that arc: δ q★ = 1.`[M2:docs/m2_rho_ge_four_audit_corrections_note.md:27] The south side lies on that
   arc. The parent audit:
   `So δ(q★) = 1 is paper (EP) wherever used`[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:31].
   (a) The inherited argument is stated under the reachability audit's hypotheses, which the note retains (its line
   9); the record line it cites reads

   > `Retain the audit’s hypotheses: ordered odd returns u < v on the actual blank trajectory, BlankReturnDataEq u v, FirstSinglePass u v ρ, failure of the immediate +2 slide, and ρ ≥ 4.`[M2:docs/m2_rho_ge_four_audit_corrections_instruction_verbatim.md:16]

   and the audit's (H), its line 13, has
   `¬ BlankReturnDataEq (u + 2) (v + 2) and ρ ≥ 4`[M2:docs/m2_rho_ge_four_reachability_anchor_audit.md:13]. (H=)
   gives 4 ≤ ρ (step 13); it does not give the failed slide. (b) What the cited steps name as premises: for the cell
   `its premises are u < v and the rotor conjunct of`[M2:docs/m2_rho_ge_four_reachability_anchor_audit.md:34]
   BlankReturnDataEq; for the mask, field_eq_toggle (the audit's line 36); for the arc, the note's line 26:

   > `It uses only F-membership, the two outside neighbours and c ∈ M`[M2:docs/m2_rho_ge_four_audit_corrections_note.md:26]

   (c) The parent's reading:
   `4 ≤ ρ and terminality are never used`[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:15], and its
   separation holds `terminal or not`[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:9].
   (d) So P★ is a premise of the corollary, cited and not re-derived. At a pair whose +2 slide does not fail it rests
   on (b) and (c), earlier reports' readings (EP), not on the note's hypotheses as written; this milestone did not
   check that the failed slide is unused.
1. **δ = 1 on C★.** KT: labelDifference_admissible with constant_on_connected (δ is constant on T_u components, and
   along T_u arcs by arc_constant), and P★.
2. **A lap j with r < j < v and q★ on Γ_j.** NP (EP agreement: the parent's line 59): the argument of the private
   proof FirstContact.lean:208–228, written there for a chosen ⟨y, s⟩, run for the fixed half-edge q★. If no
   m < v − u had q★ on Γ_{u+m}, historyParity_blank_const_off_gamma at n = v − u would give h_v q★ = h_u q★, so
   δ q★ = h_u q★ + h_u q★ = 0 by
   `theorem parity_double (a : Parity) : a + a = 0`[M2:TurmiteLean/Parity/Propagation.lean:30], against P★
   (parity_one_ne_zero). An m ≤ ρ is excluded by labelDifference_zero_on_gamma:

   > `∀ k, k ≤ τ → ∀ q : LatticeHalfEdge, OnGamma (lapIter (i + k) Parity.blank) q → labelDifference i j q = 0`[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:95]

   So j = u + m. `This uses only existence and the open interval.`[C:41] Neither the number of such laps nor the
   parent's uniqueness of j₀ is used.
3. **j = r + 1.** NP, arithmetic: r < j < v = r + 2.
4. **q★ is off Γ_r.** KT: labelDifference_zero_on_gamma at k = ρ would give δ q★ = 0, against P★.
5. **OnCompanion σ_r q★.** KT:
   `lapIter (k + 1) σ = lapSymbols (lapIter k σ)`[M2:TurmiteLean/Parity/Returns.lean:112] turns step 3 into
   OnGamma (lapSymbols σ_r) q★, and onGamma_lap_confined, in its stated direction, gives
   `OnGamma σ p ∨ OnCompanion σ p`[M2:TurmiteLean/Parity/Companions.lean:94] at σ_r and q★; step 4 leaves the
   second disjunct. No converse is used.
6. **y and b.** KT, definitions:
   `∃ x u, AttachedAt σ x u ∧ (tiling σ).CurveConnected ⟨x, u⟩ p`[M2:TurmiteLean/Parity/Companions.lean:35] with
   `visitCount σ x = 1 ∧ Exchanged σ x ∧ ¬ OnGamma σ ⟨x, u⟩`[M2:TurmiteLean/Parity/Companions.lean:31] give
   a cell y and a side b with vc_r y = 1, Exchanged σ_r y, ⟨y, b⟩ off Γ_r, and T_r.CurveConnected ⟨y, b⟩ q★.
7. **Whole-component tile agreement: T_r z = T_u z for every cell z incident to C★.** NP from KT; EP agreement:
   claim A, used at the parent's line 67:

   > `So C★ keeps its tiles through T_{u+ρ} (Lap.lean:143, 176)`[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:57]

   Let ⟨z, s₁⟩ ∈ C★ and k < ρ with vc_{u+k} z > 0. gammaCell_iff gives a side s with ⟨z, s⟩ on Γ_{u+k}, so
   δ ⟨z, s⟩ = 0 (labelDifference_zero_on_gamma), while δ ⟨z, s₁⟩ = 1 (step 1): s is neither s₁ nor its T_u mate
   (arc_constant). arcEntry_pair at the tile T_u z, with arcEntry_mem and arc_constant, puts δ = 1 and δ = 0 on the
   two entry sides of z: z ∈ M. zero_below contradicts vc_{u+k} z > 0:

   > `∀ k, k < τ → ∀ x, returnMask i j x → visitCount (lapIter (i + k) Parity.blank) x = 0`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:99]

   So vc_{u+k} z = 0 for every k < ρ, and not_exchanged_of_zero, tiling_lap_of_not
   (`tiling (lapSymbols σ) x = tiling σ x`[M2:TurmiteLean/Parity/Lap.lean:144]) and lapIter_succ' give
   T_{u+k+1} z = T_{u+k} z; induction on k ≤ ρ gives T_r z = T_u z.
8. **T_u.CurveConnected q★ ⟨y, b⟩** (fourth conjunct). KT: connected_iff_of_agree at T = T_u, T' = T_r, p = q★,
   premise step 7, gives
   `T'.CurveConnected p q ↔ T.CurveConnected p q`[M2:TurmiteLean/Parity/ContactPersistence.lean:49] for every q;
   apply it to step 6 turned round by curve_equivalence.
9. **δ ⟨y, b⟩ = 1** (third conjunct). KT: step 1 at step 8.
10. **δ = 0 on the traversed arc.** KT: vc_r y = 1 and gammaCell_iff give a side s₀ with ⟨y, s₀⟩ on Γ_r;
    onGamma_mate puts the whole T_r arc of s₀ on Γ_r, where δ = 0 (labelDifference_zero_on_gamma, k = ρ). y is
    incident to C★ (step 8), so T_r y = T_u y (step 7): the traversed arc is a T_u arc of y, and b lies on the
    other one.
11. **SinglePass u v ρ y** (first conjunct). NP from KT; EP agreement: claim A,

    > `a cell of C★ passed by the lap u + ρ is a first-contact cell with its support arc on C★`[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:57]

    δ ⟨y, b⟩ = 1 and δ ⟨y, s₀⟩ = 0, so, as in step 7, y ∈ M; with vc_{u+ρ} y = 1 (step 6) this is the body of
    SinglePass at k = ρ:

    > `returnMask i j x ∧ visitCount (lapIter (i + k) Parity.blank) x = 1`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:53]

12. **0 ≤ y.2** (second conjunct). KC: topRight_cell_not_connected_lower_support (TopRightCell.lean:121), at c★
    (5.1), y, b (step 9) and s = south, contradicts step 8 if y.2 ≤ -1; so 0 ≤ y.2 (NP, integers). This is how
    lower-row separation forces the sharing contact into a row ≥ 0.
13. **Parity.** KT, gap_bound_parity:

    > `(hτ : FirstSinglePass i j τ) : i + τ + 2 + τ % 2 ≤ j`[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:144]

    With v = u + ρ + 2 this forces ρ % 2 = 0: equality requires even ρ, and ρ = 4 gives v = u + 6; by
    firstSinglePass_three_le (3 ≤ ρ) an even ρ is at least 4. For odd ρ the same theorem gives the parity-adjusted
    bound u + ρ + 3 ≤ v, a different bound: equality never holds there, and nothing here concerns odd ρ or pairs
    with v > u + ρ + 2.

Steps 8, 9, 11 and 12 give the conclusion for this y and b.

### 5.3 What it gives, and what not

`The conclusion supplies some sharing contact at each pair satisfying equality.`[C:43]
At each pair satisfying (H=), given P★: a first-contact cell y in a row ≥ 0, passed once and exchanged by the lap r,
with a support half-edge ⟨y, b⟩ on C★.

> `Existence of an actual pair, sharing for a prescribed upper contact, and the general same-side case remain open.`[C:43]

The y found is some cell, not a prescribed one; for v > u + ρ + 2 step 3 does not apply, and nothing here decides
there whether a first-contact cell in a row ≥ 0 shares C★.

> `The argument supplies no base anchor, terminal-pair exclusion or identification c★ = x.`[C:43]

Remark (NP, read against the parent's lines 59, 63 and 67): at such a pair the hypothesis of the parent's
conditional connection, `If q★ lies on Γ_{u+ρ+1}`[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:67],
holds by step 3, and steps 6 to 8 put the pair in the parent's case

> `(a) the lap u + ρ exchanges y, and m₀ = u + ρ`[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:63]

### 5.4 Which step uses which hypothesis (direct uses)

- v = r + 2: step 3 (step 13 reads it).
- FirstSinglePass u v ρ: steps 2, 4, 7, 10 and 13; and c★ of 5.1, through the statement of
  topRight_cell_ne_first_contact.
- P★ (EP): steps 1, 2 and 4; through them steps 3 and 5–12; not step 13.
- u < v: steps 2, 12 and 13, and 5.1. Odd u and v, BlankReturnDataEq u v: steps 1, 2, 4, 7 and 10–13, and 5.1.
- 4 ≤ ρ and ¬ BlankReturnDataEq (u + 2) (v + 2): used by none of steps 1–13; (H=) gives 4 ≤ ρ (step 13); for the
  premise P★ see step 0.

## 6. Two replacement passages for the parent audit

The parent audit is not edited. Each passage is given with (i) the affected clauses, cut by script from the parent,
(ii) what the sources do not support, (iii) the replacement prose, in the parent's style, and (iv) a check,
sentence by sentence.

### 6.1 The parent's §2, line 29, “a sweep of y's support arc”

(i) The affected clause:

> «Its private proof: singlePass_later_lap takes a δ = 1 side of y (line 204), finds it on an origin curve before v (line 208), excludes the laps up to u + ρ (line 226) and gives `u + ρ < j ∧ j < v ∧ 0 < visitCount (lapIter j Parity.blank) y`[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:201], a sweep of y's support arc;»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:29]

(ii) Not supported: the final clause. The private statement exports only

> `u + ρ < j ∧ j < v ∧ 0 < visitCount (lapIter j Parity.blank) y`[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:201]

Its proof chooses one entry side,
`∃ s : Side, labelDifference u v ⟨y, s⟩ = 1`[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:204],
and puts the half-edge ⟨y, s⟩ on an origin curve,

> `∃ m, m < v - u ∧ OnGamma (lapIter (u + m) Parity.blank) ⟨y, s⟩`[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:208]

Neither the statement nor the proof puts the other half-edge of y's T_u support arc on Γ_j. T_j may pair s
differently: an exchange switches the tile,
`tiling (lapSymbols σ) x = (tiling σ x).switch`[M2:TurmiteLean/Parity/Lap.lean:148], which changes every partner,
`t.switch.mate s ≠ t.mate s`[M2:TurmiteLean/TruchetTiles.lean:30]; a lap passing y once exchanges it exactly when
its symbol is odd, `Exchanged σ x ↔ parity (σ x) = 1`[M2:TurmiteLean/Parity/Lap.lean:168], and for the lap u + ρ
the parent found that
`No source read fixes these parities`[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:61].

(iii) Replacement, from "Its private proof:" to the semicolon:

> Its private proof: the private singlePass_later_lap states `u + ρ < j ∧ j < v ∧ 0 < visitCount (lapIter j Parity.blank) y`[M2:TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:201]
> (KT), a positive visit count at y on a later lap j, and nothing about arcs. The proof chooses an entry side s with
> δ ⟨y, s⟩ = 1 (line 204), finds the half-edge ⟨y, s⟩ on Γ_{u+m} for some m < v − u (line 208), excludes m ≤ ρ
> (line 226) and reads the count off Γ_j, j = u + m (line 224). T_j may pair s with another side than T_u does
> (Lap.lean:148 and TruchetTiles.lean:30, KT; no source read decides whether y is exchanged in between), so the proof
> places the half-edge ⟨y, s⟩ on Γ_j and says nothing about ⟨y, (T_u y).mate s⟩. A deduction that needs a prescribed
> side b with δ ⟨y, b⟩ = 1 applies the same fixed-half-edge argument to ⟨y, b⟩ (Bounds.lean:69 and 93; NP), which
> gives a lap strictly between u + ρ and v with ⟨y, b⟩ on its origin curve, not necessarily j;

(iv) Check, sentence by sentence. 1: FirstContact.lean:199–201. 2: lines 202–228 (s is one of the two entry sides
that the mask conjunct compares, lines 202–207). 3: the statements quoted in (ii) and the parent's line 61. 4: step
2 of section 5 run for ⟨y, b⟩; no source read compares the two laps. The statement (the private declaration's), the
chosen side and the curve (its proof's) and the fixed-half-edge use (NP) keep separate attributions.

### 6.2 The parent's §5, lines 71–75, “equivalently, the lap u + ρ passes a cell of C★”

(i) The affected clauses:

> «Separation: derived on paper for every admissible pair and every first-contact y in a row ≤ −1 (S2, S3); at most the upper member of each mirror pair can share (S5).»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:71]

> «First unsupported implication, for the separation: from a first-contact cell y with 0 ≤ y.2 and its support arc on C★ (equivalently, the lap u + ρ passes a cell of C★) to a contradiction with (H) or with c★'s single departure.»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:71]

> «Given δ(q★) = 1, (S) is equivalent to: no cell carrying a half-edge of C★ has positive visit count in lapIter (u + ρ) Parity.blank (NP, claim A).»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:73]

> «given δ(q★) = 1, equivalently some cell carrying a half-edge of C★ has positive visit count in lapIter (u + ρ) Parity.blank.»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:75]

> «the version for every first-contact y fails (S5).»[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:75]

(ii) Not supported as written. Line 71's parenthesis equates a condition on a named y (its support half-edges on
C★) with an existential condition on the lap u + ρ. At a fixed admissible pair with δ(q★) = 1, claim A gives only
that a passed cell of C★ is some first-contact cell with a support half-edge on C★ (the parent's line 57); for a
named y the sources give one direction: if y shares, y is a cell incident to C★, and the lap u + ρ passes it
(vc_{u+ρ} y = 1 is a conjunct of SinglePass, Contact.lean:53), so that lap passes a cell incident to C★. The
equivalences of lines 73 and 75 hold pair by pair, at a pair with δ(q★) = 1, and the direction from (S) also needs
the separation, since (S) speaks only of rows ≥ 0. The mirror clauses rest on S4 and S5 (lines 45, 47), arguments
at one given pair; "fails" presupposes such a pair, and none is exhibited.

(iii) Replacements, in the parent's style (R1–R9 numbered for (iv)):

> [line 71, first clause] (R1) Separation: derived on paper for every admissible pair and every first-contact y in a
> row ≤ −1 (S2, S3), and kernel-checked in this milestone as `theorem topRight_cell_not_connected_lower_support`[M2:TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean:121]
> (KC): for odd u < v with BlankReturnDataEq u v, a top-right cell c★ of F, a cell y in a row ≤ −1 and a side b with
> δ ⟨y, b⟩ = 1, no side s of c★ gives a half-edge ⟨c★, s⟩ T_u-connected to ⟨y, b⟩; the theorem has no ρ, no
> FirstSinglePass and no SinglePass hypothesis. (R2) At a given admissible pair, a first-contact cell and its mirror,
> also a first-contact cell (S4), are not both connected to q★ through support half-edges (S5), and the one in a row
> ≤ −1 is connected through none (KC): there only the member in a row ≥ 0 can share.

> [line 71, second clause] (R3) First unsupported implication, for the separation: from a first-contact cell y with
> 0 ≤ y.2 and a side b with δ ⟨y, b⟩ = 1 and T_u.CurveConnected q★ ⟨y, b⟩ to a contradiction with (H) or with c★'s
> single departure. (R4) For a named y, such a b makes y a cell incident to C★ that the lap u + ρ passes
> (visitCount (lapIter (u + ρ) Parity.blank) y = 1). (R5) At a fixed admissible pair with δ(q★) = 1, some
> first-contact cell y has a side b with δ ⟨y, b⟩ = 1 and T_u.CurveConnected q★ ⟨y, b⟩ if and only if some cell z
> incident to C★ has 0 < visitCount (lapIter (u + ρ) Parity.blank) z (NP: rightwards z = y; leftwards claim A, with
> `∀ x, (returnMask i j x ∧ 0 < visitCount (lapIter (i + τ) Parity.blank) x) ↔ SinglePass i j τ x`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:153],
> makes z a first-contact cell with a support half-edge on C★), and such a y lies in a row ≥ 0 (the separation).
> (R6) A visit at a cell z incident to C★ supplies z itself; it does not show that a prescribed first-contact cell
> shares.

> [line 73] (R7) Given δ(q★) = 1, at a fixed admissible pair (S) holds there exactly when no cell z incident to C★
> has 0 < visitCount (lapIter (u + ρ) Parity.blank) z (NP, claim A and the separation).

> [line 75, first clause] (R8) given δ(q★) = 1, at a fixed admissible pair (C) holds there exactly when some cell z
> incident to C★ has 0 < visitCount (lapIter (u + ρ) Parity.blank) z; the y of (C) is then such a z, not a
> prescribed first-contact cell.

> [line 75, second clause] (R9) at a given admissible pair the version for every first-contact y fails there:
> FirstSinglePass supplies a first-contact cell, it or its mirror (S4) lies in a row ≤ −1, and that cell has a
> support half-edge (`theorem singlePass_support_side`[M2:TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean:153], KC)
> but none connected to q★ (KC; on paper S2–S3, as S5 uses them).

(iv) Check, sentence by sentence. R1: the parent's lines 41 and 43 (S2, S3, its paper derivation) and 71, and the
module's first theorem, whose hypotheses section 3 lists. R2: S4,
`SinglePass u v ρ y ↔ SinglePass u v ρ (ςy)`[M2:docs/m2_top_right_first_contact_shared_base_curve_audit.md:45],
and S5 (line 47), EP; the first theorem at s = south. R3: line 71 in half-edge form (the half-edges of y's T_u
support arc are its sides with δ = 1). R4: Contact.lean:53. R5: steps 7 and 11 of section 5 (claim A re-derived,
NP), mask_positive_iff_singlePass (KT) and the first theorem; δ ⟨z, s⟩ = 1 rests on δ(q★) = 1. R6: R5's leftward
direction yields z; no source read gives the converse for a named y. R7 and R8: the one-pair instances of the
parent's (S) and (C), with R5. R9: FirstSinglePass (Contact.lean:57), S4,
`def reflectCell (c : Cell) : Cell := (c.1, -1 - c.2)`[M2:TurmiteLean/Parity/Reflection.lean:45] (of a cell and its
mirror one lies in a row ≤ −1), the two theorems of the module, and S2–S3 with S5 (the parent's lines 41, 43, 47).
S2–S5 and claim A stay the parent's, the mirror invariance of M the plateau report's (through S4), the Lean
statements KT or KC; new (NP) are only the pair-by-pair quantifiers and R5's assembly.

In the parent's own terms (its lines 73 and 75): at a pair satisfying (H=), given P★, the one-pair instance of (C)
holds and the one-pair instance of (S) fails, since 4 ≤ ρ holds there (step 13) and section 5 supplies a y with
SinglePass u v ρ y and 0 ≤ y.2 and a side b with δ ⟨y, b⟩ = 1 and T_u.CurveConnected ⟨c★, south⟩ ⟨y, b⟩ (NP,
conditional on (H=) and P★; no such pair is exhibited). No other sentence of the parent audit was re-audited in this
milestone.

## 7. Verification

### 7.1 Builds

The subagent's development compile of the module (`lake env lean`, 12:03:38–12:03:41) exited 0 at its first
attempt. `lake build TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell` (12:04:16–12:04:18) exited 0 with
`Build completed successfully (181 jobs).`, building the module and replaying nine inherited ones; the final
`lake env lean` (12:04:37–12:04:39) exited 0 with the two `#print axioms` messages. The repository build
`lake build` (in the background, started and ended at 12:04:52) exited 0; its output has two lines, the completion
line `Build completed successfully (35 jobs).` and the exit line, and names no module. Side by side: the root file
`TurmiteLean.lean` has no occurrence of `Highways` (the subagent's count, 13:58:31), and the default build reports 35
jobs where the build of the module reports 181. The module is built explicitly. No output line holds warning, error
or sorry.

### 7.2 The statements against the contract

The orchestrating session fixed both statements before the subagent's first brief, in `targets_fixed.lean` (50
lines, sha256 `2c88e9bef4b7bf81f0f25d453970f35032e426b0b5a83a1a5b9d2df63e71425e`: two propositions under `#check`,
elaborated once, 11:48:48–11:48:51, exit 0). Its `conform_orch.lean`, last written at 11:54:09, before the module
existed (12:03:30), writes the contract in the commission's notation; run once (12:17:14–12:17:18, exit 0, no
line with error, warning or sorry), it accepts eight examples: the two fixed propositions, the whole contract with
the cell chosen once (also at ρ = 4 and with the unused hypotheses of section 3), the boundary rows, and the second
theorem alone and with the first. By the session's comparisons the printed types equal its targets, the axioms are
[propext, Classical.choice, Quot.sound] for each, and the run of record's signatures (2,879 bytes, 43 lines) equal
the targets after the normalisation its script states; W11 pins them byte for byte. The session read the module in
full and found no step it could not follow and no extra hypothesis. The subagent's own conformance file, written
apart, compiled at 12:08:12–12:08:15 with exit 0 and no warning; all its examples were accepted, and its text
comparison (12:15:07) found the plainly printed types equal to the printed targets.

### 7.3 The focused driver

> `Follow the focused procedure of docs/m2_top_right_cell_first_contact_report.md. Inventory all new kernel declarations by defining module and exact kernel identity, including private and generated names.`[C:54]

The driver's files are those of section 2: `KernelAudit.lean` audits by defining module, `check_outputs.py` scans
and checks (W1–W11), and `expected_theorem_statements.txt`, the reference of W11, is Lean's output for the
signatures, made by the subagent at 12:54:56–12:54:59. The subagent derived the four program files from those of
`scripts/plateau_top_right_cell/` by 32 exact textual replacements; the orchestrating session read every remaining
difference and accepted them unchanged. The run of record (13:13:35–13:13:42, 206 lines) exited 0 with
`verify_plateau_lower_row_separation: PASS`; its five outputs equal the subagent's development run's
(12:56:24–12:56:38). Its inventory, by script from its table and transcript:

| index | kind | defining module | name (as the transcript prints it) | dependencies |
|---|---|---|---|---|
| 0 | theorem | `TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell` | `TurmiteLean.Highways.PlateauLowerRowSeparation.singlePass_support_side` | propext, Classical.choice, Quot.sound |
| 1 | theorem | `TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell` | `TurmiteLean.Highways.PlateauLowerRowSeparation.topRight_cell_not_connected_lower_support` | propext, Classical.choice, Quot.sound |
| 2 | theorem | `TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell` | `TurmiteLean.Highways.PlateauLowerRowSeparation.topRight_cell_not_connected_lower_support._proof_1_1` | propext, Quot.sound |
| 3 | theorem | `TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell` | `_private.TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell.0.TurmiteLean.Highways.PlateauLowerRowSeparation.not_meetsLine_of_labelDifference_eq_one` | propext, Classical.choice, Quot.sound |
| 4 | theorem | `TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell` | `_private.TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell.0.TurmiteLean.Highways.PlateauLowerRowSeparation.origin_mem_walkFootprint` | propext, Classical.choice, Quot.sound |

The exact kernel identities are in `focused/plateau_lower_row_separation_kernel_identities.txt` (trailer
`end 5 14 843`). `Check axiom dependencies against propext, Classical.choice and Quot.sound.`[C:54] Only these three
occur (W3). `Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts.`[C:54] The scan refuses the
words sorry, admit, axiom, native_decide, unsafe and implemented_by and eight command strings (#eval and #reduce
among them) anywhere in the module, and in its code every declaration word but theorem, every attribute and every
public theorem but the two targets. The subagent's 33 controls (21 checker runs, 9 scans, 3 refused shell runs, two
of them in or under the development destination, which stayed unchanged) each behaved as required; the scan of a copy
with the second theorem private was to be reported: it passes, and the checker refuses the outputs such a module
gives (W4, W10). The session's own sample of the checker, written before it saw the driver, behaved as wanted in 61
of 62 cases; the exception, a limit inherited from the model, is that the lexical scan passes a public theorem of a
target's short name inside a nested namespace (W9 refuses its audit record). The session's run of the final checker
on the run of record's files: exit 0 for the scan and the check.

### 7.4 The exporter and nanoda check

> `Reconcile export roots with an independently obtained inventory.`[C:54]

> `Export the dependency closure from an isolated snapshot of the final sources and run the pinned nanoda checker and its controls.`[C:54]

The orchestrating session ran the pinned exporter and nanoda checker (12:18:33–12:21:21) on the module as handed
back after Phase 1, unchanged since: an isolated snapshot of 180 modules (the module and 179 of its import closure),
a fresh serial build (12:18:40–12:20:50, every exit 0) and an inventory by defining module of 5 constants, all
export roots. By the session's figures (D1, L) these steps ran while the subagent worked on Phase 1b, in which it
started no Lean or Lake process (its logs agree), and no window of a build or checker process of either party meets
another. The export (13,124,886 bytes, sha256
`0f224a03e2713dc7c85c42d069dd402545aa5707c97f64c9273e207e9fc9fed3`) holds exactly their closure; nanoda printed
`Checked 3310 declarations with no errors`, exit 0, with only the three permitted axioms; the reviewed comparator's
read-back matched 3,310 records. Controls: a valid fixture exit 0, an ill-typed one 101, a forbidden-axiom one 1,
one mutation control per public theorem, each 101. The export roots, the session's inventory and the driver
transcript's names are the same 5, and so are those of the subagent's Phase 1 inventory, last modified at 12:09:34,
before the session's roots file (12:21:03); the driver's inventory was not blind to the session's count, given in
its Phase 2 brief. The tools are the reviewed audit's, pinned against the manifests under
`docs/m6_nanoda_audit_record_evidence/`. The check is independent of Lean's kernel in implementation; it is not
independent of the orchestrating session, which ran it.

### 7.5 The three inherited scripts

> `Run the inherited scripts/verify_parity.sh, scripts/plateau_slide_failure/verify_plateau_slide_failure.sh and scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh serially, each into a distinct fresh destination outside every prior archive.`[C:56]

The subagent ran each once, serially, started in the background, with no Bash command of its own before the
completion notice:

| script | start–end | exit | last line | lines |
|---|---|---|---|---|
| `scripts/verify_parity.sh` | 13:07:37–13:11:19 | 0 | `verify_parity: PASS` | 1,182 |
| `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` | 13:12:23–13:12:37 | 0 | `verify_plateau_slide_failure: PASS` | 308 |
| `scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` | 13:13:03–13:13:12 | 0 | `verify_plateau_top_right_cell: PASS` | 200 |

No output line holds warning or error. The fourteen, five and five outputs are identical to the files at the root,
in `focused_f2_f3/` and in `focused/` of `docs/m2_top_right_cell_first_contact_evidence/`, as blobs of 487ffcd1 and
in the working tree, by the subagent's comparison and by the session's; the verifier's captured output equals the
earlier `verify_parity_output.txt`. By the session's check of modification times in the repository's tree, run 1
wrote, in the repository outside `.git`, only its fourteen outputs and the six tracked
`scripts/*/TheoremStatements.lean` (none differing from the baseline, none under `.lake`), and runs 2 to 4 wrote
nothing in the repository outside `.git`. The verifier wrote into the new evidence folder; the focused drivers, which
refuse a destination beneath a `docs/` directory whose name ends in `_evidence`, ran into fresh destinations under a
scratch parent outside the repository, and their outputs are copied into the evidence folder with their digests.
`Identify the independent evidence for the new theorem separately.`[C:56] It has three parts, none an output of the
three inherited scripts: `focused/` with `focused_run/` (the new driver's run of record), `nanoda/` (the session's
export and check) and the session's statement checks of 7.2 (`orchestrator_checks/targets_fixed.lean.txt` and
`orchestrator_checks/conform_orch.lean.txt`, with their outputs). Their independence of one another is only what 7.2
and 7.4 say.

## 8. Preservation

Before any change the orchestrating session took three baseline lists: the 9,510 tracked files (819 `.lean`
sources, 1,321 paths under `docs/m6_*` with the frozen M6 files, the parent audit and every earlier report among
them); the 8,797 files of the 112 evidence and archive directories under `docs/`; and the author's 1,514 untracked
files, given here only by their count and the digest of their content list,
`e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c`. Each of the session's state checks found the
three lists unchanged and nothing staged; each of the subagent's three `shasum -c` runs over the 9,510 tracked files
(12:12:10, 13:02:22, 13:14:12) found every file unchanged. Beyond the author's entries, every status showed only
this milestone's new paths, none inside an inherited archive. New: the record, the module, the five driver files,
the evidence folder and this report. The comparison of the commit's tree with 487ffcd1 by path, mode and blob can
only follow the commit: it is the session's check after the commit, reported to the author, not part of this
report; the last recheck of the private baseline before the commit is in the evidence folder's
`orchestrator_checks/`.

## 9. Limits, failures and unverified claims

(a) `Identify any unmet obligation precisely.`[C:60] Section 1 of the commission is met by the first theorem with
the existing one, which prove the contract, and by the second, which answers its sentence on SinglePass (sections 3
and 4; Lean examples, 7.2), in another form than its words: two public theorems where it says
`Publish a theorem`[C:20]. Section 2 is derived on paper (section 5); its premise P★ is cited, not re-derived, and
at a pair whose +2 slide does not fail it rests on earlier readings (step 0). Section 3: section 6. Section 4:
sections 7 and 8, with a new focused driver directory, which the commission's list of additions does not name, and
the focused runs in a scratch parent with copies placed (7.5). Open: the sentences quoted in section 1.

(b) The driver audits only the constants of its module's directory; its Lean traversal and its checker read one
environment and toolchain; W9 tests the shape of names only; the lexical scan does not recognise a command on none
of its lists and passes a target's short name in a nested namespace and a module with a private target (7.3); W11
compares with a file that Lean produced in this milestone; the guard does not cover a change of the file system
between its lookups and its `mkdir`.

(c) The nanoda check is the session's: independent of Lean's kernel in implementation, not of the session (7.4).

(d) From the subagent's logs; the session's audits of its record (its items H, H' and H'') give the same counts
where they give one. Breaches: two commands of Phase 1 wrote a repository path in relative form into a log
line; in Phase 1b the quotation script read the commission's record, outside that phase's reading list, in three dry
runs, and one message carried five Edit calls on a scratch file; in Phase 4b one message carried two Edit calls on a
scratch script (B4), and log lines written after the compaction name scratch files by relative paths, none a
repository path (B5); in Phase 5 one message carried two Edit calls on a scratch file (B6). In Phase 4 the harness
refused a Write of a findings file in these words (conduct log, R1):

> `Subagents should return findings as text, not write report files. Include this content in your final response instead.`

The subagent did not retry and returned that task's findings and decisions as text in its hand-back, which the
session placed, by its account, as `process/subagent_handback_phase4_stop.txt`. In Phase 4b the subagent's context
was compacted once (C1); it logged this, re-read its rules and briefs, and acted on none of what the harness
displayed with it (H12 to H17: another project's notes and memory index, another repository's status, reminders,
its own files). Notes: the quotation checker reads tagged files whole (N5); a typed "13:5x" in one clock label is
not a reading (N6); the first assembly of the first version, with a line of 121 characters, stays as written beside
the corrected text (N7); the first counting script counted block quotations as prose (N8); a staging script's first
plan run used a wrong test and wrote nothing (N9). Failed commands: a quotation check of a first draft
(Phase 1b, exit 1), a diff loop that zsh did not split (Phase 2) and the last display of the Phase 5 staging
command, which named /usr/bin/cat (exit 127); besides the refused Write, two results were flagged as errors, a
count expecting no match (14:26:51) and that display (15:21:20). Counts for Phases 1 to 3: messages with
more than one tool call, 1; commands naming a repository path in relative form, 6 (the two log lines; the four run
commands of Phase 3, stated exceptions); commands with a second `cd`, 0; the session's tool-call totals of those
phases are not compared, as the subagent's logs do not count tool calls. By the session's audits: Phase 4, 13 tool
calls, none sharing a message; Phase 4b, 76 (Bash 28, Edit 28, Read 11, Write 8, the hand-back 1) and Phase 5, 56
(Bash 17, Edit 25, Read 9, Write 4, the hand-back 1), each with one message holding two Edit calls and one
error-flagged result, and in both no command naming a repository path in relative form or with lean or lake as a
command word, no git mutation, no Write or Edit outside the subagent's scratch folder; the subagent's own counts of
these two phases agree. The session's own list is `process/my_failures.txt`. These counts end with Phase 5.

(e) Not verified: no inherited proof was re-checked by reading. The subagent read parts of some, as sections 4 to 6
cite; by the session's figures (C4') the session read the statements that the module and the paper parts cite and,
of inherited proofs, lines 202 to 228 of FirstContact.lean and the first lines of some others. The session's fresh
build compiled the inherited proofs and nanoda checked them within the closure (7.4). The earlier reports' paper
deductions cited in section 5 (EP), c★'s mask membership and south–west arc among them, were not re-derived.
Executable behaviour was not examined.

(f) No stage evaluation: the subagent's scan of the module found no decide, rfl or simp, one `omega` (on cell
coordinates) and one `rewrite`, and no forbidden string, #eval and #reduce among them; its conformance and inventory
files hold neither (its count, 13:58:31). Its inventory file and the driver's `KernelAudit.lean` traverse the
environment with `run_cmd` (the inherited drivers' technique), which runs the audit's own program over the
declarations and no term of a stage. By the session's account its Lean processes ran no #eval, no #reduce and no
stage evaluation; three scratch copies of its checker sample with such a line went only to the Python scan, which
refused each.

## 10. Evidence map

- `docs/m2_lower_row_separation_equality_case_instruction_verbatim.md`: the commission, verbatim.
- `TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean`: the module.
- `scripts/plateau_lower_row_separation/`: the focused driver.
- `docs/m2_lower_row_separation_equality_case_evidence/`: at its root the verifier's fourteen outputs,
  `verify_parity_output.txt` and `parity_run/`; `focused_f2_f3/`, `focused_top_right_cell/` and `focused/`, each with
  its `_run/` folder (the three focused runs, the last the new driver's); `nanoda/` (the session's export and check);
  `orchestrator_checks/` (the session's checks); `process/` (the session's briefs and audits, and the subagent's
  hand-backs from the Phase 4 stop on, taken from the session's record by its script, with its left-out list,
  manifest and map in `process/subagent_staging/`); `subagent/` (the subagent's logs and files); its README and
  manifest.

The usage lines that re-run the checks from the repository root, each into a NEW destination:

> `EVIDENCE=docs/<milestone>_evidence sh scripts/verify_parity.sh`[M2:scripts/verify_parity.sh:21]

> `EVIDENCE=<destination> sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`[M2:scripts/plateau_slide_failure/verify_plateau_slide_failure.sh:7]

> `EVIDENCE=<destination> sh scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh`[M2:scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh:7]

> `EVIDENCE=<destination> sh scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh`[M2:scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh:7]
