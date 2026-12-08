# M2: the south support side of c★ and a shared base curve at v = u + ρ + 2 (proof report)

## 1. Status

Two public theorems are kernel-checked by the pinned Lean (`leanprover/lean4:v4.34.1`): the commission's contract A,
`topRight_cell_south_support_side` in the new module `TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide`, and its
contract B, `topRight_cell_shared_base_curve` in the new module
`TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve`, whose proof applies A. Both are conditional on their
hypotheses (odd return indices u < v of the blank start with equal return data; for B also a least single-pass offset
ρ and v = u + ρ + 2) and say nothing about whether a pair with those hypotheses exists. Lean examples written by the
orchestrating session before the modules existed, and others by the subagent, apply both theorems to the very cell
that the existing public theorem `topRight_cell_ne_first_contact` provides. Both public contracts are proved as the
commission states them: no contract remains open. Open, in the commission's words: «Existence of an actual equality
pair, sharing for a prescribed upper contact, and the general same-side case remain open.»[C:56] The paper premise
δ(q★) = 1 of section 5 of `docs/m2_lower_row_separation_equality_case_report.md` (its step 0) is now a kernel-checked
theorem for every prescribed top-right cell (contract A), and that section's paper corollary is one too (contract B):
its displayed conclusion (5.1), clause by clause, under its hypotheses (H=) without the premise, for every prescribed
top-right cell, the cell named there included; that section's step 13 (ρ even) and its statement in 5.3 that the lap r
exchanges y are in neither theorem. The work is one local commit on the branch
`lean/m2-south-support-side-shared-base-curve-2026-12-06`.

## 2. Starting point

Times are GMT, on 2026-12-06 from 12:00 and on 2026-12-07 before 12:00. The baseline is commit
1084a422924579ab3e9b03bb0c242cd0d50d0721, sole parent 487ffcd11f38bab625d25d65bd7c666d5d6701fd; `lean-toolchain` reads
`leanprover/lean4:v4.34.1`, and `lake env lean --version` printed version 4.34.1 in the subagent's preflight
(23:00:24–23:00:25). By the session's figures, at the commission's arrival (22:43:44) HEAD was the baseline on
`lean/m2-lower-row-separation-equality-case-2026-12-06`, with 17 status entries, all untracked, and nothing staged, on
an Apple M2 (Mac14,2); the session created the branch `lean/m2-south-support-side-shared-base-curve-2026-12-06` at the
baseline (reflog time 22:47:47). The commission's sources, and its sentences on a review:

> «The proof guide is docs/m2_lower_row_separation_equality_case_report.md §5, especially the premise left open at lines 262–287.»[C:14]

> «The geometry is set out at docs/m2_rho_ge_four_reachability_anchor_audit.md:37.»[C:47]

> «The independent review accepts the lower-row theorem at 1084a422924579ab3e9b03bb0c242cd0d50d0721, sole parent 487ffcd11f38bab625d25d65bd7c666d5d6701fd. It also traces the paper proof of δ⟨c★, south⟩ = 1 without slide failure.»[C:14]

Neither the subagent nor the session has seen that review, which both know only from these two sentences; nothing here
rests on it. The record `docs/m2_south_support_side_shared_base_curve_instruction_verbatim.md` holds the session's
11-line header and the commission's 62 lines (73 lines, 13,740 bytes, sha256
`b771be742916f7dd9bdb512bec77cbcb2bdde769d637e3b68d2f7c87438ce2a4`); the session placed it, and the subagent's count
and digest agree. A tag [C:n] cites its line n. The milestone's sources are seven new files, and no existing file
changed (`git diff --stat` was empty at each of the subagent's seven state checks up to this version); by script:

| file | lines | bytes | sha256 |
|---|---:|---:|---|
| `TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean` | 377 | 25460 | `5e921324ef222e50ef35f939b6cf30b7e49bdcc69edd2f2dc2b91e071907319f` |
| `TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean` | 257 | 17838 | `f8cfb56fc9375919c5c6d44d624fe1e7015860f03d6ad7f0a9999e9f09f56d22` |
| `scripts/plateau_south_support_side/KernelAudit.lean` | 82 | 5501 | `ee7ec4300003549d9a21890f475bf059f4cfa2f0e66a39bb2a99bf3087311c57` |
| `scripts/plateau_south_support_side/TheoremStatements.lean` | 8 | 660 | `a8a0f08c65e525c968ff9e21cdf6be2910985cf16d04d025e300d34d538df102` |
| `scripts/plateau_south_support_side/check_outputs.py` | 527 | 29244 | `0b706f60bf09e5311b52e65c4f5e081ebebe9a3c79eddd00cd13ffdbef603be8` |
| `scripts/plateau_south_support_side/expected_theorem_statements.txt` | 80 | 5178 | `4a23f8e2417d5f19ef65ff1aa199255ae8e1dff190e131f4647b4bcbbfbc9f6c` |
| `scripts/plateau_south_support_side/verify_plateau_south_support_side.sh` | 511 | 35159 | `122bc89a3cc581d94e61c949c3574842770c5aad8d814b2e9804e8b4616307e3` |

## 3. The two theorems and their contracts

`topRight_cell_south_support_side`, in `TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide`, has in this order
`(u v : Nat)`, `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`, `(c : Cell)` and the three conjuncts of
TopRight F c, and concludes `labelDifference u v ⟨c, Side.south⟩ = 1`. `topRight_cell_shared_base_curve`, in
`TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve`, has `(u v ρ : Nat)`, the same four hypotheses,
`FirstSinglePass u v ρ`, `v = u + ρ + 2`, `(c : Cell)` and the same conjuncts, and concludes `∃ y : Cell, ∃ b : Side,
SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ labelDifference u v ⟨y, b⟩ = 1 ∧ (tiling (lapIter u Parity.blank)).CurveConnected ⟨c,
Side.south⟩ ⟨y, b⟩`. Lean's own print, with fully qualified names and proof terms, copied by script from the
signatures of the new driver's run of record:

```
TurmiteLean.Highways.PlateauSouthSupportSide.topRight_cell_south_support_side : ∀ (u v : Nat),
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
              TurmiteLean.Highways.PlateauSeparation.labelDifference u v { cell := c, side := TurmiteLean.Side.south } =
                1
TurmiteLean.Highways.PlateauSouthSupportSide.topRight_cell_shared_base_curve : ∀ (u v ρ : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          TurmiteLean.Highways.PlateauFirstContact.FirstSinglePass u v ρ →
            v = u + ρ + 2 →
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
                  ∃ y b,
                    TurmiteLean.Highways.PlateauFirstContact.SinglePass u v ρ y ∧
                      0 ≤ y.snd ∧
                        TurmiteLean.Highways.PlateauSeparation.labelDifference u v { cell := y, side := b } = 1 ∧
                          (TurmiteLean.Parity.tiling
                                (TurmiteLean.Parity.lapIter u TurmiteLean.Parity.blank)).CurveConnected
                            { cell := c, side := TurmiteLean.Side.south } { cell := y, side := b }
```

The commission's abbreviations (lines 22 to 27 of the record, by script), which the statements replace by their
right-hand sides, TopRight F c by its three conjuncts:

```
  t(i) = returnTime Parity.blank blank_blockAligned.finiteRotorSupport i
  F = walkFootprint Parity.blank (t u) (t v)
  Tᵢ = tiling (lapIter i Parity.blank)
  δ = labelDifference u v
  TopRight F c = c ∈ F ∧ (∀ d ∈ F, d.2 ≤ c.2) ∧
                  (∀ d ∈ F, d.2 = c.2 → d.1 ≤ c.1)
```

Lean prints t(i) with its proof term, `∀ d ∈ F,` as `∀ (d : TurmiteLean.Cell), d ∈ F →`, `d.2` as `d.snd` and ⟨c,
Side.south⟩ as `{ cell := c, side := TurmiteLean.Side.south }`. Below, c★ is the theorems' `c`, q★ = ⟨c★, south⟩ and r
= u + ρ; y, b and j are as in the commission. Its sentences on the contracts:

> «The public contract uses only the common return hypotheses and TopRight.»[C:33]

A has exactly these.

> «Derive the single departure, mask membership and arc facts used by your proof.»[C:33]

Private helpers derive them (4.1, 4.2, 4.4).

> «Keep ρ, the gap equality and the outcome of the +2 slide out of A's hypotheses.»[C:33]

A has no ρ, no gap equality, no `FirstSinglePass` and no hypothesis on `BlankReturnDataEq (u + 2) (v + 2)`.

> «Additionally assume FirstSinglePass u v ρ and v = u + ρ + 2.»[C:35]

B adds exactly these.

> «Apply A inside B.»[C:40]

At line 234 of `SharedBaseCurve.lean`.

> «Discharge support, persistence, lap membership and attachment in Lean.»[C:40]

All four are proved there (section 5): support (δ = 1 at q★, on C★, at ⟨y, b⟩), lap membership, attachment, and
persistence (the tiles of C★ kept to Tᵣ, the connection carried back).

> «Both contracts must work without a failed slide or a lower bound on ρ.»[C:40]

Neither statement assumes a failed slide or a bound on ρ; examples apply B at ρ = 4, and both contracts with an unused
successful slide.

> «Check them with separately written Lean examples. Include an example that obtains the existing c★ from topRight_cell_ne_first_contact and applies both results to that very witness. This binds the label and the shared curve to the one-departure cell known to differ from every first-contact cell.»[C:40]

Two files do this. The session's `conform_orch.lean` (generated from its fixed targets, last modified at 22:53:39,
before the subagent wrote the modules at 23:20:44 and 23:25:03 by the session's audit) states the contracts in the
commission's notation; the session ran it at 23:45:46–23:45:50 and, on the corrected bytes (7.2), at
23:56:03–23:56:07, exit 0, and it accepts eleven examples (the two fixed propositions and nine more), its C3 the
binding one. The subagent's `conform.lean`, written in its Phase 1 conformance step (from 23:29:24), after the modules
and apart from the session's file, accepts A and B at a prescribed cell, the binding example (the cell of
`topRight_cell_ne_first_contact` obtained once, with its conjuncts, one departure and difference from every
first-contact cell, A's label and B's contact y ≠ c★), B at ρ = 4, both contracts with an unused
`BlankReturnDataEq (u + 2) (v + 2)`, and the fixed propositions; the subagent ran it at 23:29:46–23:29:49 (exit 0, no
error, warning or sorry) and at 23:53:37–23:53:39 (the same output apart from time lines).

B keeps `u < v`, although the gap equality implies it: the session so decided, since «Throughout, u and v are odd
natural return indices, u < v, and BlankReturnDataEq u v holds.»[C:20] covers both contracts. B's witnesses are
existential, `∃ y b`: a cell, then a side.

## 4. Proof of contract A: the label at the south side

The proof is the main theorem (lines 342–373 of `SouthSide.lean`) with sixteen private helpers; inherited declarations
are cited at their head lines. The helpers bind a list `L`, a cell `c` or `x`, a side `s` and a half-edge `p`; at
their uses `L` is F and the cell is c★.

### 4.1 One departure at the prescribed cell

> «A uses the actual half-open interval [t(u), t(v)).»[C:44]

F and the departure count are taken over the times t(u), …, t(v) − 1.

> «One way to obtain the departure count for the prescribed cell is firstSinglePass_exists followed by topRight_cell_ne_first_contact.»[C:44]

`topRight_cell_one_departure` (`TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean:101`) takes that way: line
115 obtains a least single-pass offset τ from `firstSinglePass_exists`
(`TurmiteLean/Highways/PlateauFirstContact/Contact.lean:139`), inside the proof, and line 116 the cell c′ of
`topRight_cell_ne_first_contact` (`TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean:262`) at τ, with its
top-right conjuncts and its one departure.

> «Identify its witness with c★ by the row maxima in both directions, then the column maxima on their common row.»[C:44]

`topRight_cell_unique` (`TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean:89`) gives equal rows from the
two row maxima (line 94), then equal columns from the two column maxima (line 97); line 117 replaces c′ by c★, and
line 361 takes the count.

> «The public existential in returns_even_cell_raised alone does not identify c★.»[C:44]

`returns_even_cell_raised` is not used.

### 4.2 Mask membership

> «W_symbols_interval and W_returnTime_symbols turn the single departure into a symbol increment of one at c★.»[C:45]

`one_departure_mem_returnMask` (`TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean:121`) applies
`W_symbols_interval` (`TurmiteLean/Parity/IntervalVisits.lean:103`) from t(u) for t(v) − t(u) steps at line 130, with
t(u) < t(v) from `returnTime_lt_of_lt` (`TurmiteLean/Parity/BoundedReturns.lean:72`), and rewrites both ends by
`W_returnTime_symbols` (`TurmiteLean/Parity/Returns.lean:199`) at lines 142–143: the symbol of c★ at v is its symbol
at u plus `increment 1`.

> «The symbol therefore changes.»[C:45]

By `symbol_add_increment_ne` (`TurmiteLean/Parity/NonRepetition.lean:138`), at line 148.

> «By field_eq_toggle and toggleOn_of_not, c★ lies in returnMask u v.»[C:45]

By contradiction (line 144): off the mask, `field_eq_toggle` (`TurmiteLean/Highways/PlateauSeparation/Shadow.lean:66`)
and `toggleOn_of_not` (`TurmiteLean/Parity/ComponentToggle.lean:87`) would keep the symbol (lines 146–147). Line 363
takes the membership.

### 4.3 The closing move and the two unchanged counters

The commission's sentences, with the helpers where they happen:

> «The row maximum excludes c★’s north neighbour from F.»[C:46] «The column maximum excludes its east neighbour.»[C:46]

`north_neighbour_absent` and `east_neighbour_absent`, applied at lines 365 and 366.

> «For every move in the interval, place both endpoints in F using cell_mem_walkFootprint and succ_mem_walkFootprint.»[C:46] «The final move lands at the common return cell.»[C:46]

`move_endpoints_mem`, `closing_move_end_mem` and `blank_return_cells_eq`.

> «Use crossesAt and W_counters_eq_moves (TurmiteLean/Parity/History.lean) to show the north and east counters are unchanged between the two returns.»[C:46] «Convert those counter equalities to δ = 0 on the two named sides.»[C:46]

`no_move_crosses`, `countP_range_add_of_false`, `counters_eq_of_no_crossing` and
`labelDifference_zero_of_counters_eq`, composed by `labelDifference_zero_of_absent`.

This is the first half of «the proofs of the closing-move and component-agreement steps»[C:71]. The ten statements
with their doc lines, and the `open Classical in` of line 243, by script from `SouthSide.lean`:

```
/-- Step (a3): the row maximum excludes the north neighbour of a top-right cell from the list. -/
private theorem north_neighbour_absent (L : List Cell) (c : Cell) (hrow : ∀ d ∈ L, d.2 ≤ c.2) :
    neighbour c Side.north ∉ L := by

/-- Step (a3): the column maximum excludes the east neighbour of a top-right cell from the list. -/
private theorem east_neighbour_absent (L : List Cell) (c : Cell) (hcol : ∀ d ∈ L, d.2 = c.2 → d.1 ≤ c.1) :
    neighbour c Side.east ∉ L := by

/-- The common return cell: the head cells at the times t u and t v are both (0, 0). -/
private theorem blank_return_cells_eq (u v : Nat) :
    (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).cell =
      (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)).cell :=

/-- THE CLOSING MOVE: the move at the last time t v − 1 ends at the head cell at t v, the common return cell, in F. -/
private theorem closing_move_end_mem (u v : Nat) (huv : u < v) :
    (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v - 1 + 1)).cell ∈
      walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) := by

/-- Step (a3): both endpoints of every move at a time of [t u, t v) lie in F (the closing move at n = t v − 1). -/
private theorem move_endpoints_mem (u v : Nat) (huv : u < v) (n : Nat)
    (h₁ : returnTime Parity.blank blank_blockAligned.finiteRotorSupport u ≤ n)
    (h₂ : n < returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) :
    (W Parity.blank n).cell ∈ walkFootprint Parity.blank
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
      (W Parity.blank (n + 1)).cell ∈ walkFootprint Parity.blank
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) := by

/-- Step (a3): no move at a time of [t u, t v) crosses the edge of ⟨c, s⟩ if the neighbour through s is not in F. -/
private theorem no_move_crosses (u v : Nat) (huv : u < v) (c : Cell) (s : Side)
    (hs : neighbour c s ∉ walkFootprint Parity.blank
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)) :
    ∀ k, returnTime Parity.blank blank_blockAligned.finiteRotorSupport u ≤ k →
      k < returnTime Parity.blank blank_blockAligned.finiteRotorSupport v →
      ¬ crossesAt (initial Parity.blank emptyVisited zeroCounters) k ⟨c, s⟩ := by

/-- Step (a4): a Boolean predicate false at every time of [a, a + n) adds nothing to its count over `List.range`. -/
private theorem countP_range_add_of_false (f : Nat → Bool) (a : Nat) :
    ∀ n, (∀ k, a ≤ k → k < a + n → f k = false) →
      (List.range (a + n)).countP f = (List.range a).countP f := by

open Classical in
/-- Step (a4): with no crossing move in [t u, t v), the actual counter of p is the same at t v as at t u. -/
private theorem counters_eq_of_no_crossing (u v : Nat) (huv : u < v) (p : LatticeHalfEdge)
    (hno : ∀ k, returnTime Parity.blank blank_blockAligned.finiteRotorSupport u ≤ k →
      k < returnTime Parity.blank blank_blockAligned.finiteRotorSupport v →
      ¬ crossesAt (initial Parity.blank emptyVisited zeroCounters) k p) :
    (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)).counters p =
      (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).counters p := by

/-- Step (a4): equal actual counters of p at t v and at t u give equal history labels, so δ p = 0. -/
private theorem labelDifference_zero_of_counters_eq (u v : Nat) (p : LatticeHalfEdge)
    (hcnt : (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)).counters p =
      (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).counters p) :
    labelDifference u v p = 0 := by

/-- Steps (a3) and (a4): δ vanishes at a side of `c` whose neighbour through that side is not in F. -/
private theorem labelDifference_zero_of_absent (u v : Nat) (huv : u < v) (c : Cell) (s : Side)
    (hs : neighbour c s ∉ walkFootprint Parity.blank
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)) :
    labelDifference u v ⟨c, s⟩ = 0 :=
```

- `north_neighbour_absent` (lines 150–156). By `neighbour_north_coords` (`TurmiteLean/Parity/ExtremalCell.lean:25`)
  the north neighbour of `c` lies in the row c.2 + 1. The row maximum excludes that row from `L`.
- `east_neighbour_absent` (lines 158–164). By `neighbour_east_coords` (`TurmiteLean/Parity/ExtremalCell.lean:29`) the
  east neighbour lies in the same row, in the column c.1 + 1. The column maximum on that row excludes it from `L`.
- `blank_return_cells_eq` (lines 166–171). By `atOrigin_W_returnTime` (`TurmiteLean/Parity/Returns.lean:225`), at u
  and at v, the head cells at t(u) and t(v) are both (0, 0). This common return cell is what the closing move needs.
- `closing_move_end_mem` (lines 173–181), the closing move. F holds the head cells at the times t(u), …, t(v) − 1, so
  the last move, at t(v) − 1, ends at the head cell at t(v), which is not among them and needs its own argument.
  `succ_mem_walkFootprint` (`TurmiteLean/Parity/NonRepetition.lean:114`) puts the end cell of any move of the interval
  in F given equal head cells at the interval's two ends; in its proof only the last move needs that equality, which
  makes its end cell the head cell at t(u). `blank_return_cells_eq` supplies the equality, and line 181 applies the
  lemma at n = t(v) − 1.
- `move_endpoints_mem` (lines 183–198). For a move at a time n in [t(u), t(v)), `cell_mem_walkFootprint`
  (`TurmiteLean/Parity/NonRepetition.lean:73`) gives the start cell (line 193) and, if n + 1 < t(v), the end cell
  (line 195); otherwise n = t(v) − 1 (line 196) and the closing move gives it (line 198). So `succ_mem_walkFootprint`
  serves the closing move alone.
- `no_move_crosses` (lines 200–224). By the definition `crossesAt` (`TurmiteLean/Parity/History.lean:30`), the move at
  time k crosses the edge of ⟨c, s⟩ when ⟨c, s⟩ is its exit half-edge or that half-edge's cross. The neighbour of `c`
  through `s` is then the move's end cell, by the step rule at the variable time k (line 217), or its start cell, by
  `cross_involutive` (`TurmiteLean/Lattice.lean:23`) at lines 220–222, so it would lie in F, against the hypothesis.
- `countP_range_add_of_false` (lines 226–241). A Boolean predicate false at every time of [a, a + n) adds nothing to
  its count over `List.range`. The proof is an induction on n with `countP_range_succ`
  (`TurmiteLean/Parity/IntervalVisits.lean:38`).
- `counters_eq_of_no_crossing` (lines 243–262). `W_counters_eq_moves` (`TurmiteLean/Parity/History.lean:52`) gives the
  actual counter of `p` at time n as the number of moves at the times 0, …, n − 1 that cross its edge (line 259). With
  no crossing move in [t(u), t(v)), the counter is the same at the two returns (lines 260–262).
- `labelDifference_zero_of_counters_eq` (lines 264–277). The history label `historyParity`
  (`TurmiteLean/Parity/DecisionDomains.lean:269`) is the parity of that counter at the return time (line 272). Equal
  counters thus give equal labels h, and δ = h + h = 0 by `parity_double` (`TurmiteLean/Parity/Propagation.lean:30`),
  at line 277.
- `labelDifference_zero_of_absent` (lines 279–286). It composes the three: δ⟨c, s⟩ = 0 when the neighbour of `c`
  through `s` is not in F. The main theorem applies it at north and east, lines 368 and 369.

Here the proof follows the commission's route without departure.

### 4.4 The pairing of the two zero sides and the value at the literal south side

> «Mask membership distinguishes the two entry-arc labels.»[C:47]

By the definition `changeMask` (`TurmiteLean/Parity/AdmissibleChange.lean:78`), δ differs at the two entry sides of a
mask cell.

> «By labelDifference_admissible and arc constancy, the two zero sides must be paired together in Tᵤ.»[C:47]

`labelDifference_admissible` (`TurmiteLean/Highways/PlateauSeparation/Shadow.lean:59`), at line 371, makes δ
admissible at u, hence constant along the arcs of Tᵤ by its field `arc_constant`
(`TurmiteLean/Parity/AdmissibleChange.lean:67`), which `arcEntry_value` (lines 288–294) restates for entry sides with
`arcEntry_mem` (`TurmiteLean/Parity/Symbols.lean:103`). `north_east_paired` (lines 296–314) argues by contradiction
(line 301): were north not paired with east, `arcEntry_pair` (`TurmiteLean/Parity/Symbols.lean:119`) would make the
entry sides of their arcs the two entry sides of c★, both with δ = 0.

> «The south–west arc carries one.»[C:47] «Prove the claimed value at the literal Side.south.»[C:47]

`south_side_one` (lines 316–340): south is then neither north nor its mate, so by `arcEntry_pair` the entry sides
carry δ at north and at south, which differ; δ is 0 at north, so 1 at south by `parity_eq_one_of_ne`
(`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:54`) and `parity_one_ne_zero`
(`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:62`), concluded at the literal `Side.south` (line 373).

> «The geometry is set out at docs/m2_rho_ge_four_reachability_anchor_audit.md:37.»[C:47] «An equivalent checked argument is welcome.»[C:47]

The proof keeps the commission's route; it does not use the audit's identification of the support arc as «the arc of
its forced visit»[M2:docs/m2_rho_ge_four_reachability_anchor_audit.md:37].

The classical steps of this module: `Classical.byContradiction` at lines 144 (mask membership) and 301 (the pairing),
and `open Classical in` at line 243, since `W_counters_eq_moves` counts with `decide (crossesAt …)` under the «open
Classical»[M2:TurmiteLean/Parity/History.lean:25] of its file and `decide_eq_false` at line 262 needs that instance.

## 5. Proof of contract B: the shared base curve at v = u + ρ + 2

The proof is the main theorem (lines 212–253 of `SharedBaseCurve.lean`) with seven private helpers.

> «Set r = u + ρ, q★ = ⟨c★, Side.south⟩ and C★ equal to its component in Tᵤ.»[C:51] «Keep q★ fixed throughout.»[C:51]

The helpers take a half-edge `q` with δ q = 1 (and bind a cell of its component as `z`, a side as `s₁`, a half-edge as
`p`); the main theorem applies them only to ⟨c, Side.south⟩ (lines 235, 237 and 239), so q★ stays fixed.

### 5.1 The lap on which q★ lies on the origin curve, and the attachment

> «By A and historyParity_blank_const_off_gamma, some lap j in [u,v) has q★ on Γⱼ.»[C:53]

Line 234 gives δ q★ = 1 by A. `onGamma_next_lap`
(`TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:126`) shows by contradiction (line 130) that some
lap u + m with m < v − u has q★ on its origin curve: otherwise `historyParity_blank_const_off_gamma`
(`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:69`) equates the history labels at u and v (line 134), and
`parity_double` gives δ q★ = 0 (lines 136–139).

> «By labelDifference_zero_on_gamma none through r does.»[C:53] «Thus r < j < v, and equality gives j = r + 1.»[C:53]

`labelDifference_zero_on_gamma` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:93`) excludes m ≤ ρ (lines
147–150); for ρ < m, the bound m < v − u and the gap equality give u + m = u + ρ + 1 (line 144).

> «Apply onGamma_lap_confined to q★ on the next origin curve.»[C:53] «Since q★ is off Γᵣ, OnCompanion and AttachedAt give a singly passed, exchanged site y and a side b off Γᵣ connected to q★ in Tᵣ.»[C:53]

`onCompanion_of_onGamma_next` (`TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:153`) rewrites the
stage of the lap r + 1 by `lapIter_succ'` (`TurmiteLean/Parity/Returns.lean:112`), at line 157, and applies
`onGamma_lap_confined` (`TurmiteLean/Parity/Companions.lean:93`), at line 158: q★ lies on Γᵣ, excluded since δ = 0
there (line 160), or on a companion of the lap r. Line 237 unfolds `OnCompanion`
(`TurmiteLean/Parity/Companions.lean:34`) and `AttachedAt` (`TurmiteLean/Parity/Companions.lean:30`) into a cell y
passed once and exchanged by the lap r, a side b with ⟨y, b⟩ off Γᵣ, and a Tᵣ-connection from ⟨y, b⟩ to q★; the
exchange and the position off Γᵣ are discarded, unused.

### 5.2 The component agreement and the transfer of the connection

The commission's sentences, with the helpers where they happen:

> «Justify tile agreement on every cell incident to C★ through Tᵣ.»[C:54] «If such a cell z were visited at u + k with k < ρ, gammaCell_iff and labelDifference_zero_on_gamma would supply a side with δ = 0.»[C:54] «Its side on C★ has δ = 1 by AdmissibleChange.constant_on_connected in Tᵤ.»[C:54] «Show these values put z in the mask using the two base arcs and their entry sides.»[C:54] «This contradicts zero_below.»[C:54]

`component_cell_unvisited`, with `changeMask_of_sides_ne`.

> «Zero visits keep each tile fixed by not_exchanged_of_zero and tiling_lap_of_not.»[C:54] «Induct up to r.»[C:54] «The agreement needed ends before the exchanges of lap r take effect.»[C:54]

`component_tile_agree`.

> «Apply connected_iff_of_agree with T = Tᵤ and T′ = Tᵣ to transfer the attachment connection back to Tᵤ.»[C:54]

`connection_transfer`.

This is the second half of «the proofs of the closing-move and component-agreement steps»[C:71]. The three statements
with their doc lines, by script from `SharedBaseCurve.lean`:

```
/-- Step (b3): no cell of the T_u component of a half-edge with δ = 1 is visited by a lap u + k with k < ρ. -/
private theorem component_cell_unvisited (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (z : Cell) (s₁ : Side)
    (hz : (tiling (lapIter u Parity.blank)).CurveConnected q ⟨z, s₁⟩) :
    ∀ k, k < ρ → visitCount (lapIter (u + k) Parity.blank) z = 0 := by

/-- Step (b3): the tile of such a cell is the same in T_{u+k} as in T_u for every k ≤ ρ (so T_r = T_u there). -/
private theorem component_tile_agree (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (z : Cell) (s₁ : Side)
    (hz : (tiling (lapIter u Parity.blank)).CurveConnected q ⟨z, s₁⟩) :
    ∀ k, k ≤ ρ → tiling (lapIter (u + k) Parity.blank) z = tiling (lapIter u Parity.blank) z := by

/-- Step (b3): a T_r connection from a half-edge to q, for q with δ q = 1, is a T_u connection from q. -/
private theorem connection_transfer (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (q : LatticeHalfEdge)
    (hq : labelDifference u v q = 1) (p : LatticeHalfEdge)
    (hp : (tiling (lapIter (u + ρ) Parity.blank)).CurveConnected p q) :
    (tiling (lapIter u Parity.blank)).CurveConnected q p := by
```

- `component_cell_unvisited` (lines 165–179). For ⟨z, s₁⟩ in the Tᵤ component of q★ (z a cell incident to C★), δ⟨z,
  s₁⟩ = 1 by `AdmissibleChange.constant_on_connected` (`TurmiteLean/Parity/AdmissibleChange.lean:146`), at line 173.
  Were z visited by the lap u + k with k < ρ (line 174), `gammaCell_iff` (`TurmiteLean/Parity/Companions.lean:43`)
  would give a side s with ⟨z, s⟩ on that lap's origin curve, so δ⟨z, s⟩ = 0 by `labelDifference_zero_on_gamma` (lines
  176–177). These two values put z in the mask (line 178): `changeMask_of_sides_ne`
  (`TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:102`) places the two sides on different arcs of
  the tile of z in Tᵤ, by the arc constancy that `arcEntry_label_eq`
  (`TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:94`) restates for entry sides, so
  `arcEntry_pair` gives the two entry sides different values. `zero_below`
  (`TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:97`), by which no lap u + k with k < ρ visits a mask
  cell, contradicts the visit (line 179).
- `component_tile_agree` (lines 181–197). By induction on k (line 188), z has the same tile in T_{u+k} as in Tᵤ for
  every k ≤ ρ; in the step from k < ρ, z is unvisited by the lap u + k, so `not_exchanged_of_zero`
  (`TurmiteLean/Parity/Lap.lean:176`) and `tiling_lap_of_not` (`TurmiteLean/Parity/Lap.lean:143`), with
  `lapIter_succ'`, keep its tile (line 196). The helper compares only the tilings T_{u+k}, k ≤ ρ, with Tᵤ, giving Tᵣ =
  Tᵤ at z; no step uses the lap r, whose exchanges first show in T_{r+1}, so the agreement needed ends before they
  take effect.
- `connection_transfer` (lines 199–210). The premise of `connected_iff_of_agree`
  (`TurmiteLean/Parity/ContactPersistence.lean:47`) with T = Tᵤ, T′ = Tᵣ and base q★, that Tᵣ and Tᵤ agree at the cell
  of every half-edge Tᵤ-connected to q★, is `component_tile_agree` at k = ρ (line 208). The equivalence is used from
  Tᵣ to Tᵤ (`.mp`, line 210) on the attachment connection turned round by the symmetry of `curve_equivalence`
  (`TurmiteLean/TilingConnectivity.lean:18`), giving the fourth conjunct at line 239.

### 5.3 Mask membership of y, SinglePass, and the row of y

> «At this same y, the side b now has δ = 1, while a side traversed on Γᵣ has δ = 0.»[C:55] «Deduce mask membership.»[C:55]

δ⟨y, b⟩ = 1 by constancy along the transferred connection (line 242); the visit count 1 of y gives by `gammaCell_iff`
a side s₀ with ⟨y, s₀⟩ on Γᵣ (lines 243–244), where δ = 0 (line 245); `changeMask_of_sides_ne` puts y in the mask
(line 246), with no tile agreement needed at y.

> «Together with the attachment’s visit count of one this gives SinglePass u v ρ y.»[C:55]

By the definition `SinglePass` (`TurmiteLean/Highways/PlateauFirstContact/Contact.lean:52`), at line 253.

> «Apply topRight_cell_not_connected_lower_support at s = Side.south to rule out y.2 ≤ −1 and conclude 0 ≤ y.2.»[C:55]

By contradiction (line 249): if y.2 ≤ −1 (line 252), `topRight_cell_not_connected_lower_support`
(`TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean:121`), applied at line 251 to c★, to y, to b with
δ⟨y, b⟩ = 1 and to s = `Side.south`, denies the Tᵤ-connection of line 239. The only classical steps of this module are
`Classical.byContradiction` at lines 130, 174 and 249.

## 6. Scope of the result

The commission's fourth bullet of section 3, sentence by sentence:

> «Equality requires even ρ by gap_bound_parity.»[C:56]

`gap_bound_parity` (`TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:143`) concludes «i + τ + 2 + τ % 2 ≤
j»[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:144] for odd i < j with equal return data and least
single-pass offset τ, so v = u + ρ + 2 forces ρ % 2 = 0, which B neither assumes nor concludes. The session's example
C8 derives it; the subagent's file has no such example.

> «At ρ = 4 it reads v = u + 6, and slide_requires_five already forces failure of the immediate slide in this special case.»[C:56]

`slide_requires_five` (`TurmiteLean/Highways/PlateauTerminalSliding/Slide.lean:72`) concludes «BlankReturnDataEq
(i + 2) (j + 2) → 5 ≤ τ»[M2:TurmiteLean/Highways/PlateauTerminalSliding/Slide.lean:74] for odd i and j with equal
return data and least single-pass offset τ. B does not assume that failure: the session's example C7 and one of
the subagent's apply B at ρ = 4, and the session's C9 derives the failure.

> «The witness y is existential at each pair satisfying the hypotheses.»[C:56]

B's conclusion begins `∃ y b` and names neither.

> «Existence of an actual equality pair, sharing for a prescribed upper contact, and the general same-side case remain open.»[C:56] «Leave anchor and reachability audits for later.»[C:56]

The theorems say nothing about a pair with v > u + ρ + 2, identify y with no named contact, give no base anchor and
nothing for the terminal ρ ≥ 4 question, and state neither that a pair satisfying their hypotheses exists nor that
none does.

## 7. Verification

### 7.1 Builds

> «Build each new proof module explicitly and run the repository build serially on the M2.»[C:60]

The subagent's builds and compiles, from its logs (every exit status 0; each `lake env lean` of a module printed only
its `#print axioms` output, `[propext, Classical.choice, Quot.sound]`):

| phase | command | start–end | result |
|---|---|---|---|
| 1 | `lake env lean` on `SouthSide.lean`, first attempt | 23:21:01–23:21:04 | axioms output only |
| 1 | `lake build TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide` | 23:21:37–23:21:41 | `Build completed successfully (183 jobs).` |
| 1 | `lake env lean` on the final `SouthSide.lean` | 23:23:22–23:23:26 | axioms output only |
| 1 | `lake env lean` on `SharedBaseCurve.lean`, first attempt | 23:25:12–23:25:14 | axioms output only |
| 1 | `lake build TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve` | 23:25:29–23:25:30 | `Build completed successfully (185 jobs).` |
| 1 | `lake env lean` on the final `SharedBaseCurve.lean` | 23:28:35–23:28:38 | axioms output only |
| 1 | `lake build` | 23:28:58 | `Build completed successfully (35 jobs).` |
| 1b | `lake build TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide` | 23:51:55–23:51:59 | `Build completed successfully (183 jobs).` |
| 1b | `lake build TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve` | 23:52:26–23:52:29 | `Build completed successfully (185 jobs).` |
| 1b | `lake env lean` on each final file | 23:52:49–23:52:50 | axioms output only |
| 1b | `lake build` | 23:52:57–23:52:58 | `Build completed successfully (35 jobs).` |
| 3 | `lake build`, of record | 00:35:34 | `Build completed successfully (35 jobs).` only |

No output holds a warning. The repository build names neither module, hence the explicit builds. In the new driver's
run of record Lake replayed both modules, already built in Phase 1b (output lines 190 and 201; 185 jobs at line 205),
and the driver then compiled each module file anew with `lake env lean` (lines 209 and 213).

### 7.2 The statements against the contracts

The session fixed both statements before the subagent's first brief, in `targets_fixed.lean` (63 lines, 4,191 bytes,
sha256 `922f65b41b266cbbfa3b315ed4aeebb3a95e92285188f0d7c26a4ca67ade8f46`; two propositions under `#check`, elaborated
at 22:52:13–22:52:17, exit 0). By its scripts each printed type equals its printed target, plainly and with proof
terms (four comparisons), each `#print axioms` gives `[propext, Classical.choice, Quot.sound]`, and the signatures
that the driver captured (development run and run of record, the same bytes) equal the targets after the stated
normalisation; W11 pins them byte for byte. The session read both modules in full and found no step it could not
follow and no extra hypothesis. Its check of the paragraphs «Inherited, not
reproved.»[M2:TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean:62] found one wrong attribution (finding
F1): `initial` (`TurmiteLean/Parity/Walker.lean:71`), declared in `Walker`, was listed under `Returns`. The subagent
confirmed it and corrected lines 66 to 69 of `SouthSide.lean` by one Edit in Phase 1b (25,457 bytes, sha256
`fefbe1b4d0660e44fb1257d889e93a4126951f3ebe981e9d67e1804afa845faf`, before; 25,460 bytes, sha256
`5e921324ef222e50ef35f939b6cf30b7e49bdcc69edd2f2dc2b91e071907319f`, after); both parties' diffs show those lines only.
The subagent found the plainly printed types of its conformance run equal, line for line, to the session's printed
targets.

### 7.3 The focused driver

> «Follow the focused verification at 1084a422.»[C:60] «Inventory every new proof-module declaration by defining module and exact kernel identity, including private and generated constants.»[C:60] «Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts.»[C:60]

In `scripts/plateau_south_support_side/`, `KernelAudit.lean` lists every constant defined in the two modules with its
kernel identity and axioms, `TheoremStatements.lean` prints the signatures, `check_outputs.py` scans the sources and
checks the outputs (W1 to W11), `expected_theorem_statements.txt` is Lean's own output for the signatures
(00:08:00–00:08:04) and W11's reference, and `verify_plateau_south_support_side.sh` runs all into a fresh destination
behind the model's guard. A script of 28 asserted replacements (91 applications) made the four program files from
those of `scripts/plateau_lower_row_separation/`; the session compared all five files with the model's and accepted
every remaining difference. The development run (00:09:01–00:09:15) and the run of record (00:34:44–00:34:52) each
exited 0 with `verify_plateau_south_support_side: PASS`, with the same five outputs. The inventory, by script from the
run of record (modules under `TurmiteLean.Highways.PlateauSouthSupportSide`):

| # | kind | module | name | dependencies |
|---:|---|---|---|---|
| 0 | thm | SharedBaseCurve | `TurmiteLean.Highways.PlateauSouthSupportSide.topRight_cell_shared_base_curve` | propext, Classical.choice, Quot.sound |
| 1 | thm | SharedBaseCurve | `TurmiteLean.Highways.PlateauSouthSupportSide.topRight_cell_shared_base_curve._proof_1_1` | propext, Classical.choice, Quot.sound |
| 2 | thm | SouthSide | `TurmiteLean.Highways.PlateauSouthSupportSide.topRight_cell_south_support_side` | propext, Classical.choice, Quot.sound |
| 3 | thm | SharedBaseCurve | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve.0.TurmiteLean.Highways.PlateauSouthSupportSide.arcEntry_label_eq` | propext, Classical.choice, Quot.sound |
| 4 | thm | SharedBaseCurve | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve.0.TurmiteLean.Highways.PlateauSouthSupportSide.changeMask_of_sides_ne` | propext, Classical.choice, Quot.sound |
| 5 | thm | SharedBaseCurve | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve.0.TurmiteLean.Highways.PlateauSouthSupportSide.component_cell_unvisited` | propext, Classical.choice, Quot.sound |
| 6 | thm | SharedBaseCurve | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve.0.TurmiteLean.Highways.PlateauSouthSupportSide.component_tile_agree` | propext, Classical.choice, Quot.sound |
| 7 | thm | SharedBaseCurve | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve.0.TurmiteLean.Highways.PlateauSouthSupportSide.component_tile_agree._proof_1_1` | propext, Quot.sound |
| 8 | thm | SharedBaseCurve | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve.0.TurmiteLean.Highways.PlateauSouthSupportSide.component_tile_agree._proof_1_2` | propext, Classical.choice, Quot.sound |
| 9 | thm | SharedBaseCurve | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve.0.TurmiteLean.Highways.PlateauSouthSupportSide.connection_transfer` | propext, Classical.choice, Quot.sound |
| 10 | thm | SharedBaseCurve | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve.0.TurmiteLean.Highways.PlateauSouthSupportSide.onCompanion_of_onGamma_next` | propext, Classical.choice, Quot.sound |
| 11 | thm | SharedBaseCurve | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve.0.TurmiteLean.Highways.PlateauSouthSupportSide.onGamma_next_lap` | propext, Classical.choice, Quot.sound |
| 12 | thm | SharedBaseCurve | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve.0.TurmiteLean.Highways.PlateauSouthSupportSide.onGamma_next_lap._proof_1_1` | propext, Quot.sound |
| 13 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.arcEntry_value` | propext, Classical.choice, Quot.sound |
| 14 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.blank_return_cells_eq` | propext, Classical.choice, Quot.sound |
| 15 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.closing_move_end_mem` | propext, Classical.choice, Quot.sound |
| 16 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.closing_move_end_mem._proof_1_1` | propext, Classical.choice, Quot.sound |
| 17 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.closing_move_end_mem._proof_1_2` | propext, Classical.choice, Quot.sound |
| 18 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.countP_range_add_of_false` | propext, Quot.sound |
| 19 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.countP_range_add_of_false._proof_1_1` | propext, Quot.sound |
| 20 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.countP_range_add_of_false._proof_1_2` | propext, Quot.sound |
| 21 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.counters_eq_of_no_crossing` | propext, Classical.choice, Quot.sound |
| 22 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.counters_eq_of_no_crossing._proof_1_1` | propext, Classical.choice, Quot.sound |
| 23 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.east_neighbour_absent` | propext, Quot.sound |
| 24 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.east_neighbour_absent._proof_1_1` | propext, Quot.sound |
| 25 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.labelDifference_zero_of_absent` | propext, Classical.choice, Quot.sound |
| 26 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.labelDifference_zero_of_counters_eq` | propext, Classical.choice, Quot.sound |
| 27 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.move_endpoints_mem` | propext, Classical.choice, Quot.sound |
| 28 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.move_endpoints_mem._proof_1_1` | propext, Classical.choice, Quot.sound |
| 29 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.no_move_crosses` | propext, Classical.choice, Quot.sound |
| 30 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.north_east_paired` | propext, Classical.choice, Quot.sound |
| 31 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.north_neighbour_absent` | propext, Quot.sound |
| 32 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.north_neighbour_absent._proof_1_1` | propext, Quot.sound |
| 33 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.one_departure_mem_returnMask` | propext, Classical.choice, Quot.sound |
| 34 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.south_side_one` | propext, Classical.choice, Quot.sound |
| 35 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.topRight_cell_one_departure` | propext, Classical.choice, Quot.sound |
| 36 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.topRight_cell_unique` | propext, Quot.sound |
| 37 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.topRight_cell_unique._proof_1_1` | propext, Quot.sound |
| 38 | thm | SouthSide | `_private.TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide.0.TurmiteLean.Highways.PlateauSouthSupportSide.topRight_cell_unique._proof_1_2` | propext, Quot.sound |

So 39 theorems: 2 public, 23 private declarations and 14 generated auxiliaries; 27 in `SouthSide`, 12 in
`SharedBaseCurve`. The session accepted the non-private name of the auxiliary
`topRight_cell_shared_base_curve._proof_1_1`, W9 admitting auxiliaries by name shape. The kernel identities are in
`focused/plateau_south_support_side_kernel_identities.txt` (trailer `end 39 105 7373`); every dependency is `propext`,
`Classical.choice` or `Quot.sound` (W3). The scan refuses in a module, comments included, sorry, admit, axiom,
native_decide, unsafe, implemented_by and eight command strings (#eval and #reduce among them), and in code listed
declaration words, attributes and public theorems other than the targets; both modules pass. Of the subagent's 42
controls (40 checker or scan runs on tampered copies, 2 refused shell runs), 39 behaved as required; the 3 report
items are passing scans of copies with a target made private (the checker refuses the outputs such a module set gives:
W4, and W10 for the missing signature) or with a public theorem named like the other target. The session's sample of
the checker, written before it saw the driver, behaved as wanted in 68 of 71 cases; it states the others as limits:
the scan passes a target's short name in a nested namespace (its audit record is refused); the checker passes a table
row naming `SharedBaseCurve` as the first target's module, a public name carrying no module component (the session's
inventory agrees with the table); and the scan passes a copy of `SharedBaseCurve.lean` also declaring the first
target's short name. The session's own run of the final checker on the run of record's files exited 0.

### 7.4 The exporter and nanoda check

> «Obtain an independent inventory from the compiled environment and reconcile it with the export roots. Export the dependency closure from an isolated snapshot of the final sources. Run pinned nanoda with the three-axiom policy (propext, Classical.choice, Quot.sound), the valid and negative controls, and a rejected proof-body mutation for each public target.»[C:60]

By the session's figures, it ran this check after the subagent's Phase 1b hand-back and before the Phase 2 brief, on
the frozen modules, while the subagent waited (23:56:30–23:56:31 and 23:56:43–23:59:22, every step exit 0). An
isolated snapshot of 184 modules (the two new ones and 182 others of the import closure of `SharedBaseCurve`) built
serially from fresh (136.0 s); its inventory by defining module has 39 theorems, all export roots. The pinned exporter
wrote 26,425,726 bytes (sha256 `fe9bb095bbcb4058844f536d52aa17241061c9211e0fadf0a34ac716cf5e6813`), exactly the
closure of the roots, with only the three axioms; the pinned nanoda, allowed exactly those, printed
`Checked 3514 declarations with no errors` (exit 0), and the reviewed comparator's read-back matched the 3,514
records. A valid fixture exited 0, an ill-typed one 101, a forbidden-axiom one 1, and a mutation of each public
theorem (its own statement as its body) 101, the export's digest unchanged. Roots, the session's inventory and the
driver's transcript hold the same 39 names, with equal module and kind in every table row; the subagent's inventories
of Phase 1 (23:31:44) and Phase 1b (23:53:47) hold them too and predate the session's roots file (23:59:06), but the
driver's inventory followed the Phase 2 brief, which gave the session's counts. The tools are the reviewed audit's,
pinned against the manifests under `docs/m6_nanoda_audit_record_evidence/`. The check is independent of Lean's kernel
in implementation and exports from a fresh snapshot build; it is not independent of the session, which ran it, nor a
third party's.

### 7.5 The four inherited drivers

The commission's sentence and table (lines 62 to 67 of the record, by script):

```
Run the four inherited drivers serially into separate fresh destinations outside every archive. Compare their standard outputs byte for byte with the 1084a422 blobs under docs/m2_lower_row_separation_equality_case_evidence/ as follows.

  scripts/verify_parity.sh                                          root, 14 outputs
  scripts/plateau_slide_failure/verify_plateau_slide_failure.sh       focused_f2_f3/, 5
  scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh     focused_top_right_cell/, 5
  scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh   focused/, 5
```

The subagent ran each script once, serially; by the session's script on its record, every run of record and the
repository build were started in the background.

| script | start–end | exit | last line | lines |
|---|---|---|---|---|
| `scripts/verify_parity.sh` | 00:27:34–00:31:19 | 0 | `verify_parity: PASS` | 1,182 |
| `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` | 00:32:44–00:32:58 | 0 | `verify_plateau_slide_failure: PASS` | 308 |
| `scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` | 00:33:28–00:33:37 | 0 | `verify_plateau_top_right_cell: PASS` | 200 |
| `scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh` | 00:34:06–00:34:14 | 0 | `verify_plateau_lower_row_separation: PASS` | 206 |

No output line holds warning or error. By both parties' comparisons the fourteen, five, five and five outputs equal
the 1084a422 blobs and working-tree files at the root, in `focused_f2_f3/`, in `focused_top_right_cell/` and in
`focused/` of `docs/m2_lower_row_separation_equality_case_evidence/`, and the verifier's captured output equals the
earlier `verify_parity_output.txt`. By the session's modification-time check, run 1 wrote outside `.git` and `.lake`
only its fourteen outputs and the six tracked `scripts/*/TheoremStatements.lean` (unchanged), the later runs nothing,
and no run wrote under `.lake`. The verifier accepts no destination outside `docs/`, so it wrote into the new evidence
folder; each focused driver refuses one beneath a `docs/` directory whose name ends in `_evidence`, so those runs
wrote into fresh scratch destinations, their outputs placed as byte copies with digests. The new theorems' evidence,
`focused/` with `focused_run/` (the new driver) and `nanoda/` (the session's check), is named apart from the folders
of the inherited runs.

## 8. Preservation

Before any change the session hashed three baseline lists (22:47:17–22:47:28): the 9,982 tracked files (among them the
822 Lean sources and the 1,321 paths under `docs/m6_*`), the 9,261 tracked files of the 113 inherited archive
directories, and the author's 1,514 untracked files, given by count and digest only:

> «Report only its count and SHA-256, expected 1,514 and e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c.»[C:69]

The first list holds every tracked file, so the commission's «frozen M6 files, the toolchain, and all prior reports
and evidence»[C:69] are in it as far as they are tracked files; neither party singled out or counted the frozen M6
files, while the session also checked the toolchain file and the archive directories on their own. Each state check of
the session found the three lists unchanged and nothing staged; its state check after Phase 5 (03:00:16) found the
author's 17 status entries and four new ones (the record and the module, driver and evidence directories), and no
status entry under the 113 archive directories. Each of the subagent's four `shasum -c` runs over the tracked list
found all 9,982 files unchanged: the Phase 1 run at 23:33:41–23:33:45; the runs of Phases 1b, 2 and 3 inside state
checks that the clock readings 23:54:10–23:54:14, 00:14:30–00:14:34 and 00:36:03–00:36:07 bracket. New: the record,
the two modules, the five driver files, the evidence folder and this report. The comparison of the commit's tree with
1084a422 by path, mode and blob follows the commit: it is the session's check, reported to the author, and cannot be
in this report; the last recheck of the private baseline before the commit is in the evidence folder's
`orchestrator_checks/`.

## 9. Limits, failures and unverified claims

(a) The commission's obligations. Preamble: the session's checks and branch (section 2); both parties read
`AGENTS.md`. Section 1: both contracts proved as stated, with separately written examples, the binding one included
(section 3). Section 2: followed bullet by bullet, without an equivalent argument (section 4). Section 3: the first
three bullets followed (section 5), the fourth is section 6. Section 4:

> «Use fresh sibling module paths, a verbatim record of this commission, one proof report and focused evidence.»[C:60]

These are a new sibling module directory, the record, this report, and the evidence folder with a new driver directory
under `scripts/`, which the session counts as focused evidence; its other obligations: 7.1 to 7.5 and section 8. The
subagent makes the one commit, under the session's brief; the comparison of the commit's tree with 1084a422 is the
session's (section 8). Met in another form than the commission's words: the commission asks for «separate fresh
destinations outside every archive»[C:62], and the accepted verifier, which accepts no destination outside `docs/`,
wrote its outputs into the new evidence folder, this milestone's own and not one of the 113 inherited archive
directories, a reading ("outside every inherited archive") that is the session's decision, reported to the author as
such; the focused runs of record went into a scratch parent, with copies placed (7.5); and the arc-entry value of an
admissible δ is proved privately in each module (`arcEntry_value`, `arcEntry_label_eq`), private declarations being
invisible across modules. Open, in the commission's words:

> «Existence of an actual equality pair, sharing for a prescribed upper contact, and the general same-side case remain open.»[C:56]

(b) The driver audits only the constants defined in the two new modules (the inherited ones are the accepted
verifier's and the earlier drivers' concern); its Lean traversal and its checker read one environment under one
toolchain; W9 tests the shape of names only; the scan is lexical, not a Lean parser, and passes a target's short name
in either module or in a nested namespace, and a module whose target is made private; W11 compares with a file that
Lean produced in this milestone, not with the contracts (7.2); and, as the shell driver says, «nothing but that
exclusive mkdir protects against»[M2:scripts/plateau_south_support_side/verify_plateau_south_support_side.sh:75] a
change of the file system between the guard's lookups and that `mkdir`. The session's three limits are in 7.3.

(c) The nanoda check is the orchestrating session's: independent of Lean's kernel in implementation, not of the
session (7.4).

(d) Every failure, breach and correction in the subagent's logs, Phases 1 to 6 up to the writing of this version (none
in Phase 1b), with the session's record stamps where its audits give them:

| phase | clock | event |
|---|---|---|
| 1 | between 23:00:42 and 23:10:03 | a `grep` of `TurmiteLean/Basic.lean` found no line; the search went on in other named files |
| 1 | 23:34:32 and 23:36:44 | two commands appended log text quoting the repository-relative status line of the new module directory |
| 1 | 23:36:44 | the conduct log records that the step-1 log entry, inserted with the Edit tool, names repository paths in relative form |
| 1 | 23:36:54 | correction: the entry of 23:36:44 counted five background commands where there were four |
| 2 | 00:07:33 | breach logged: one message held two Edit calls on a scratch script |
| 2 | 00:08:14 | a loop of `diff` commands failed, zsh not splitting a parameter; its output file is kept |
| 2 | 00:15:08 | one command appended log text naming `docs/` |
| 3 | 00:27:24, 00:32:34 and 00:36:24 | three commands appended log text with repository-relative forms; the Phase 3 hand-back did not list them |
| 4 | record stamp 00:50:06 | breach found by the session's audit: one message held two Read calls (`my_failures.txt` and `session_figures.txt` of the Phase 4 inputs); it lies before the subagent's compaction, and the subagent logged it as the session's finding (02:32:10) |
| 4 | record mark 01:05:12; 01:05:34 | context compaction: the mark in the subagent's record, by the session's audit, and the subagent's log entry at its first command after it |
| 4 | 01:06:27 (record stamp 01:05:40) | possible breach logged: after the compaction the subagent listed the top level of its scratch parent, which showed the names of the session's folders there |
| 4 | record stamp 01:06:37 | breach found by the session's audit: one message held two Read calls (the Phase 4 brief and `session_figures.txt`); the subagent confirmed it from its context and logged it (02:32:10) |
| 4 | 01:44:59 (record stamp 01:44:36) | breach logged: one message held two Edit calls on the scratch template |
| 4 | 01:55:16 (record stamp 01:55:06) | breach logged: again, one message held two Edit calls on the scratch template |
| 4 | 02:06:01 | logged after the end of the first staging tree's log copies: the report generator ran 13 times on revised templates; no run failed |
| 5 | 02:32:10 | correction logged: the Phase 4 hand-back and the first version gave 3 messages with more than one tool call in all; with the two Read pairs there are 5 |
| 5 | 02:50:55 (record stamp 02:50:43) | breach logged: one message held an Edit of the scratch claims script and the Bash call that ran it |
| 5 | 02:54:04 | the second version's claims list labelled one token wrongly (line 40, the number 11); a corrected list followed |
| 6 | 03:16:18 | correction logged: the Phase 1 state check of 23:33:26 also filtered by the module directory in relative form, which the logs had not counted |

Counts, by party. Messages with more than one tool call: 6 by the subagent's logs (one in Phase 2, four in Phase 4,
one in Phase 5, none in Phase 6 up to this version), and 6 over Phases 1 to 5 by the session's audits. Commands with a
second `cd`: 0 by both. Commands with a relative repository path, by the subagent's logs as corrected at 03:16:18: 9
as operands, all in Phase 3 (the five run commands, the brief's exceptions, and four comparisons using the brief's
object form `1084a422…:docs/…`), 6 appending such log text, all in Phases 1 to 3, and 1 with the module directory in a
search pattern beyond the prescribed one (the Phase 1 state check of 23:33:26); none in Phases 4 to 6 up to this
version; the prescribed grep pattern of the status commands also holds such forms. By the session's audits 3 in Phase
1 (with that state check), 6 in Phase 3 (the five runs and the log line of 00:32:33, not the comparisons) and 0 in
Phases 1b, 2, 4 and 5; its Phase 4 and Phase 5 audits found none of the subagent's 57 and 34 Bash commands naming such
a path or holding a second `cd`. The subagent's logs do not count tool calls, so those totals are not compared. The
session's failures list, `process/my_failures.txt`, held 24 items in the version given to the subagent in Phase 5 and
28 in that of Phase 6; the placed file is the session's last version. Events after this version are recorded in the
subagent's later hand-backs (`process/subagent_handback_phase*.txt`) and in the evidence README's section on failures
with `process/orchestrator_transcript_audits.txt`, which run to the last hand-back before the placement.

(e) Neither party re-checked or audited an inherited proof; the inherited proofs are kernel-checked through the builds
and re-checked by nanoda as dependencies (7.4). The subagent read inherited files to use their statements: in Phase 1
those that its step log lists, thirteen of them whole, among them `NonRepetition.lean` and `History.lean`, and after
its Phase 4 compaction parts of some of them again, among them the lines that hold the proofs of
`succ_mem_walkFootprint` and `W_counters_eq_moves`; 4.3 describes the first of these proofs from that reading. By the
session's figures, the session read the statements that its checks needed and, in its review of the first version,
displayed the proof of `succ_mem_walkFootprint` (lines 116 to 120 of `TurmiteLean/Parity/NonRepetition.lean`), to
check the sentence of 4.3 that describes it, with the first lines of a few other proofs, drawing nothing from those
lines. Neither party saw the independent review that the commission cites. Executable behaviour was not examined.

(f) The subagent's scan of the modules (Phase 1; unchanged in Phase 1b) found no `simp` or `norm_num`, and ten
`omega`, one `rfl` and three `decide` in `SouthSide.lean`, one `rfl` and four `omega` in `SharedBaseCurve.lean`; by
the subagent's reading none has a goal with a numeral index or time of a lap, field, visit count, return time, walk,
footprint, tiling, history label or counter (arithmetic on indices, times and coordinates, side inequalities, a
label's reflexivity, the step rule at a variable time). The modules and the subagent's conformance and inventory files
hold no `#eval` or `#reduce`; the inventory file, like `KernelAudit.lean`, reads the environment with `run_cmd`,
evaluating no stage. By the session's account its Lean processes ran no `#eval`, `#reduce` or stage evaluation; three
scratch copies of its checker sample hold such a line, read only by the checker's text scan, which refused each.

## 10. Evidence map

- `docs/m2_south_support_side_shared_base_curve_instruction_verbatim.md`: the commission.
- `TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean` and
  `TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean`: the modules.
- `scripts/plateau_south_support_side/`: the focused driver.
- `docs/m2_south_support_side_shared_base_curve_evidence/`: the accepted verifier's outputs at its root, with
  `verify_parity_output.txt` and `parity_run/`; `focused_f2_f3/`, `focused_top_right_cell/`,
  `focused_lower_row_separation/` and `focused/`, each with its `_run/` folder; `repository_build_run/`; the session's
  `nanoda/`, `orchestrator_checks/` and `process/`; the subagent's `subagent/`, with `subagent/report/` holding the
  files that built this report; a README and a manifest.

To re-run the checks from the repository root, each into a NEW destination (the verifier's inside `docs/`, the focused
drivers' outside every evidence folder), as the runs of record did but without `nice -n 19`:

```
EVIDENCE=docs/<new folder>_evidence sh scripts/verify_parity.sh
EVIDENCE=<new destination> sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh
EVIDENCE=<new destination> sh scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh
EVIDENCE=<new destination> sh scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh
EVIDENCE=<new destination> sh scripts/plateau_south_support_side/verify_plateau_south_support_side.sh
```
