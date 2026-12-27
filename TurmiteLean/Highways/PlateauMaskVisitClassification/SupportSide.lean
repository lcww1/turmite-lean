import TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs
import TurmiteLean.Parity.PairChangeConstraints

/-!
# At the shortest strict gap the return mask is the set of cells with a supporting side; a mask cell has one supporting arc, whose two half-edges carry one history label at `u` (new module)

New in the M2 milestone of 2026-12-13 on the complete shortest-gap visit-count classification for every mask cell. It
formalises target A of the commission of this milestone, part of a classification that the commission calls "a
proposed deduction" and asks to check step by step; until this module none of the three statements below was
kernel-checked (the exclusion of two supporting entry sides, proved in the previous milestone, is inherited). This
module changes no existing module, definition or theorem statement. It imports
`TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs` and `TurmiteLean.Parity.PairChangeConstraints`; every
other declaration it uses is reached through these two imports.

**Setting.** For return indices `u` and `v` of the blank start write t(i) for
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`, the time of the return `i` of the actual walk
`W Parity.blank`; σ_m for `lapIter m Parity.blank`, the stage field at `m`; T_u for
`tiling (lapIter u Parity.blank)`, the tiling of the stage field at the return `u`; and h_m(p) for
`historyParity Parity.blank blank_blockAligned m p`, the actual history label, by its definition the `Fin 2` value of
`(W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport m)).counters p % 2`: the parity of the
actual crossing counter of the half-edge `p` at the return time t(m). δ is `labelDifference u v`, by its definition
δ p = h_u(p) + h_v(p) in `Fin 2`; M is `returnMask u v`, by its definition `changeMask δ`: the cells whose two entry
sides carry different values of δ. The two ENTRY sides of a cell `x` are `(entryPair (oddColour x)).1` and
`(entryPair (oddColour x)).2` (north and south at an even cell, east and west at an odd cell); they depend on the
colour of `x` only and lie on the two different arcs of `x` in every tiling. A side `s` of `x` SUPPORTS when
δ ⟨x, s⟩ = 1. The mate of `s` in T_u is `(tiling (lapIter u Parity.blank) x).mate s`, the other end at `x` of the arc
of T_u through ⟨x, s⟩ (`Configuration.internal` of T_u maps ⟨x, s⟩ to ⟨x, that side⟩).

**What is proved.** Under the common hypotheses `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`,
`FirstSinglePass u v ρ` and `v = u + ρ + 3`:
* `returnMask_iff_exists_support_side_of_gap_three` (A1): for every cell `x`, `returnMask u v x` holds exactly when
  some side of `x` supports.
* `returnMask_support_is_one_arc_of_gap_three` (A2): a cell `x` of the mask has an entry side `s` that supports, every
  supporting entry side of `x` is `s`, the mate of `s` in T_u is a different side, and the supporting sides of `x` are
  exactly `s` and that mate: one supporting arc of T_u, with two half-edges at `x`.
* `support_sides_history_eq_of_gap_three` (A3): for every cell `x`, any two supporting sides of `x` carry the same
  history label at the return `u`. There is no mask premise: a supporting side puts `x` in the mask by A1.

**Hypotheses.** The common ones, in that order, then the cell `x`; A2 adds `returnMask u v x`, A3 two sides `s` and
`s'` and their two support hypotheses. There is no top-right, first-contact, exchange, last-visit, carrying-lap,
terminality, reachability or slide-outcome hypothesis (neither `BlankReturnDataEq (u + 2) (v + 2)` nor its negation)
and no bound or parity of ρ beyond `FirstSinglePass u v ρ`. The proof of A2 does not use `u < v`,
`FirstSinglePass u v ρ` or the gap equality (under the mask premise the two entry values of δ differ, so exactly one
entry side supports): those three arguments are named `_huv`, `_hρ` and `_hgap` (Lean's unused-variable linter), and
the statement is the fixed one. A1 and A3 pass `u < v` to the inherited exclusion theorem, which does not use it.

**How.**
(a) Admissibility and arc constancy. `labelDifference_admissible` makes δ an admissible change of the stage field at
`u`; its field `arc_constant`, constancy along the arcs of T_u, gives `labelDifference_arcEntry`: δ ⟨x, s⟩ is the
value of δ at the entry side `arcEntry (oddColour x) (tiling (lapIter u Parity.blank) x) s` of the arc of `s`
(`arcEntry_mem`: that entry side is `s` or its mate in T_u).
(b) The exclusion of two supporting entry sides, `not_both_entry_sides_support_of_gap_three` (inherited): this is
where the first-single-pass offset and the gap equality enter.
(c) A1 is `changeMask_iff_exists_side_eq_one` at σ_u and δ, with its arc-constancy hypothesis from (a) and its
hypothesis `¬ bothArcs δ x` from (b) (`bothArcs δ x` is, by its definition, δ = 1 at both entry sides of `x`).
(d) A2. `entry_sides_of_changeMask` gives δ = 1 at exactly one entry side, `s`, and δ = 0 at the other; the
uniqueness of the supporting entry side is read off these two values; `Tile.mate_ne` gives that the mate of `s` in
T_u differs from `s`; `support_sides_iff_fst` and `support_sides_iff_snd` (one for each entry side in the role of `s`)
give the supporting sides: by (a) a side supports exactly when the entry side of its arc is `s`, and the tables
`arcEntry_eq_fst_iff` and `arcEntry_eq_snd_iff` (over colours, tiles and sides) turn that into "the side is `s` or
the mate of `s` in T_u".
(e) A3. By (a) the entry sides of the arcs of `s` and `s'` support (`entry_iff_pair`, `arcEntry_entry`); by (b) they
are one entry side; `history_arcEntry` (the stage certificate at `u` is constant along the arcs of T_u,
`Certificate.label_arcEntry`, and its labels are the actual labels, `stageCertificate_eq_history`) reads both history
labels at `u` as the label of that entry side.
Every value of δ and every history label is read at a half-edge ⟨x, s⟩ of the fixed cell `x`, the history labels at
the return `u`, and the only tiling used is T_u. No lap, field, symbol, visit count, counter, label, walk or return
time is evaluated at a concrete index; the two tables range over `Bool`, `Tile` and `Side`.

**Inherited, not reproved.** `not_both_entry_sides_support_of_gap_three` (`PlateauLastVisitSupportArcs.SupportArcs`);
`parity_one_ne_zero` (`PlateauFirstContact.Bounds`); `FirstSinglePass` (`PlateauFirstContact.Contact`);
`labelDifference`, `returnMask` and `labelDifference_admissible` (`PlateauSeparation.Shadow`);
`changeMask_iff_exists_side_eq_one` and `entry_sides_of_changeMask` (`Parity.PairChangeConstraints`); `bothArcs`
(`Parity.ChangeParityCount`); `AdmissibleChange` with its field `arc_constant`, and `changeMask`
(`Parity.AdmissibleChange`); `Certificate.label_arcEntry` (`Parity.Certificate`); `stageCertificate_eq_history`
(`Parity.History`); `historyParity` (`Parity.DecisionDomains`); `blank`, `blank_blockAligned` and `stageCertificate`
(`Parity.Returns`); `BlankReturnDataEq` (`Parity.ReturnDataBridge`); `lapIter` (`Parity.Transport`); `tiling`,
`entryPair`, `arcEntry`, `entry_iff_pair`, `arcEntry_entry`, `arcEntry_mem` and `entryPair_ne` (`Parity.Symbols`);
`Tile`, `Tile.mate`, `Tile.mate_ne` and `oddColour` (`TruchetTiles`); `Configuration.internal`
(`TilingConnectivity`); `Cell` and `LatticeHalfEdge` (`Lattice`); `Side` (`Matching`); and, from Lean's core library,
among others `Or.inl`, `Or.inr` and `absurd`, with the tactic `decide` for the two tables.

**Proved again, privately.** Nothing: no private helper of a frozen module is proved again here, and the six private
helpers of this module are new.

**The theorems are CONDITIONAL** on their hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists, nor that the mask has a cell.

**Still open, and outside this module.** The visit counts are classified in the sibling module
`TurmiteLean.Highways.PlateauMaskVisitClassification.Classification`; neither module claims that any row of that
classification occurs. A fresh forcing or existence audit, longer gaps, base anchors and terminal reachability are
deferred, and whether the hypotheses force the index of the last visiting lap of the top-right cell to be even (P3)
is not addressed.
-/

namespace TurmiteLean.Highways.PlateauMaskVisitClassification
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- Step (a): by arc constancy in T_u, δ at a side of `x` is δ at the entry side of the arc of that side. -/
private theorem labelDifference_arcEntry (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (x : Cell) (s : Side) :
    labelDifference u v ⟨x, s⟩ =
      labelDifference u v ⟨x, arcEntry (oddColour x) (tiling (lapIter u Parity.blank) x) s⟩ := by
  rcases arcEntry_mem (oddColour x) (tiling (lapIter u Parity.blank) x) s with e | e
  · rw [e]
  · rw [e]
    exact ((labelDifference_admissible u v hu hv h).arc_constant ⟨x, s⟩).symm

/-- Step (e): the history label at `u` of a side of `x` is the label of the entry side of its arc in T_u. -/
private theorem history_arcEntry (u : Nat) (x : Cell) (s : Side) :
    historyParity Parity.blank blank_blockAligned u ⟨x, s⟩ =
      historyParity Parity.blank blank_blockAligned u
        ⟨x, arcEntry (oddColour x) (tiling (lapIter u Parity.blank) x) s⟩ := by
  have h₁ : (stageCertificate Parity.blank blank_blockAligned u).τ ⟨x, s⟩ =
      historyParity Parity.blank blank_blockAligned u ⟨x, s⟩ :=
    stageCertificate_eq_history Parity.blank blank_blockAligned u ⟨x, s⟩
  have h₂ : (stageCertificate Parity.blank blank_blockAligned u).τ
        ⟨x, arcEntry (oddColour x) (tiling (lapIter u Parity.blank) x) s⟩ =
      historyParity Parity.blank blank_blockAligned u
        ⟨x, arcEntry (oddColour x) (tiling (lapIter u Parity.blank) x) s⟩ :=
    stageCertificate_eq_history Parity.blank blank_blockAligned u _
  rw [← h₁, ← h₂]
  exact (stageCertificate Parity.blank blank_blockAligned u).label_arcEntry x s

/-- Step (d), a table: the arc of a side has the first entry side iff the side is that entry side or its mate. -/
private theorem arcEntry_eq_fst_iff (odd : Bool) (t : Tile) (s : Side) :
    arcEntry odd t s = (entryPair odd).1 ↔ (s = (entryPair odd).1 ∨ s = t.mate (entryPair odd).1) := by
  cases odd <;> cases t <;> cases s <;> decide

/-- Step (d), a table: the arc of a side has the second entry side iff the side is that entry side or its mate. -/
private theorem arcEntry_eq_snd_iff (odd : Bool) (t : Tile) (s : Side) :
    arcEntry odd t s = (entryPair odd).2 ↔ (s = (entryPair odd).2 ∨ s = t.mate (entryPair odd).2) := by
  cases odd <;> cases t <;> cases s <;> decide

/-- Step (d): with δ = 1 at the first entry side and 0 at the second, the supporting sides are it and its mate. -/
private theorem support_sides_iff_fst (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (x : Cell) (h₁ : labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ = 1)
    (h₂ : labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ = 0) (s' : Side) :
    labelDifference u v ⟨x, s'⟩ = 1 ↔
      (s' = (entryPair (oddColour x)).1 ∨
        s' = (tiling (lapIter u Parity.blank) x).mate (entryPair (oddColour x)).1) := by
  rw [labelDifference_arcEntry u v hu hv h x s', ← arcEntry_eq_fst_iff]
  rcases (entry_iff_pair (oddColour x) _).mp
      (arcEntry_entry (oddColour x) (tiling (lapIter u Parity.blank) x) s') with e | e
  · rw [e]
    exact ⟨fun _ => rfl, fun _ => h₁⟩
  · rw [e, h₂]
    exact ⟨fun h01 => absurd h01.symm parity_one_ne_zero, fun h21 => absurd h21.symm (entryPair_ne _)⟩

/-- Step (d): with δ = 0 at the first entry side and 1 at the second, the supporting sides are it and its mate. -/
private theorem support_sides_iff_snd (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (x : Cell) (h₁ : labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ = 0)
    (h₂ : labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ = 1) (s' : Side) :
    labelDifference u v ⟨x, s'⟩ = 1 ↔
      (s' = (entryPair (oddColour x)).2 ∨
        s' = (tiling (lapIter u Parity.blank) x).mate (entryPair (oddColour x)).2) := by
  rw [labelDifference_arcEntry u v hu hv h x s', ← arcEntry_eq_snd_iff]
  rcases (entry_iff_pair (oddColour x) _).mp
      (arcEntry_entry (oddColour x) (tiling (lapIter u Parity.blank) x) s') with e | e
  · rw [e, h₁]
    exact ⟨fun h01 => absurd h01.symm parity_one_ne_zero, fun h12 => absurd h12 (entryPair_ne _)⟩
  · rw [e]
    exact ⟨fun _ => rfl, fun _ => h₂⟩

/-- **At the shortest strict gap the return mask is the set of cells with a supporting side.** For odd return
indices `u < v` of the blank start with equal return data, least single-pass offset ρ and `v = u + ρ + 3`, a cell `x`
lies in the return mask of `u` and `v` exactly when some side `s` of `x` has label difference 1 (the sum of the actual
history labels of ⟨x, s⟩ at the two returns, each the parity of an actual crossing counter at a return time). The
cell `x` is arbitrary: no top-right, contact, exchange, label or slide hypothesis is made. -/
theorem returnMask_iff_exists_support_side_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (x : Cell) :
    returnMask u v x ↔ ∃ s : Side, labelDifference u v ⟨x, s⟩ = 1 :=
  changeMask_iff_exists_side_eq_one (lapIter u Parity.blank) (labelDifference u v) x
    (labelDifference_admissible u v hu hv h).arc_constant
    (PlateauLastVisitSupportArcs.not_both_entry_sides_support_of_gap_three u v ρ hu hv huv h hρ hgap x)

/-- **A mask cell has exactly one supporting entry side, and its supporting sides are that side and its mate in the
tiling at `u`.** Under the hypotheses of `returnMask_iff_exists_support_side_of_gap_three`, every cell `x` of the
return mask has an entry side `s` with label difference 1; every entry side of `x` with label difference 1 is `s`; the
mate of `s` in the tiling of the stage field at `u` is a different side; and a side of `x` has label difference 1
exactly when it is `s` or that mate (one supporting arc, with two half-edges at `x`). The proof uses the odd indices,
the equal return data and the mask premise only: `u < v`, the first-single-pass offset and the gap equality are not
used. -/
theorem returnMask_support_is_one_arc_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (_huv : u < v) (h : BlankReturnDataEq u v) (_hρ : FirstSinglePass u v ρ) (_hgap : v = u + ρ + 3)
    (x : Cell) (hx : returnMask u v x) :
    ∃ s : Side,
      ((s = (entryPair (oddColour x)).1 ∨ s = (entryPair (oddColour x)).2) ∧ labelDifference u v ⟨x, s⟩ = 1) ∧
      (∀ t : Side, (t = (entryPair (oddColour x)).1 ∨ t = (entryPair (oddColour x)).2) →
        labelDifference u v ⟨x, t⟩ = 1 → t = s) ∧
      (tiling (lapIter u Parity.blank) x).mate s ≠ s ∧
      (∀ s' : Side, (labelDifference u v ⟨x, s'⟩ = 1 ↔
        (s' = s ∨ s' = (tiling (lapIter u Parity.blank) x).mate s))) := by
  rcases entry_sides_of_changeMask (labelDifference u v) x hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine ⟨(entryPair (oddColour x)).1, ⟨Or.inl rfl, h₁⟩, ?_, Tile.mate_ne _ _,
      support_sides_iff_fst u v hu hv h x h₁ h₂⟩
    intro t ht ht1
    rcases ht with e | e
    · exact e
    · rw [e, h₂] at ht1
      exact absurd ht1.symm parity_one_ne_zero
  · refine ⟨(entryPair (oddColour x)).2, ⟨Or.inr rfl, h₂⟩, ?_, Tile.mate_ne _ _,
      support_sides_iff_snd u v hu hv h x h₁ h₂⟩
    intro t ht ht1
    rcases ht with e | e
    · rw [e, h₁] at ht1
      exact absurd ht1.symm parity_one_ne_zero
    · exact e

/-- **Two supporting sides of one cell carry the same history label at `u`.** Under the hypotheses of
`returnMask_iff_exists_support_side_of_gap_three`, for every cell `x` and all sides `s` and `s'` of `x` with label
difference 1, the actual history labels of ⟨x, s⟩ and ⟨x, s'⟩ at the return `u` (the parities of their actual
crossing counters at the time of that return) are equal. No mask premise is made: a supporting side puts `x` in the
mask. -/
theorem support_sides_history_eq_of_gap_three (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)
    (x : Cell) (s s' : Side) (hs : labelDifference u v ⟨x, s⟩ = 1) (hs' : labelDifference u v ⟨x, s'⟩ = 1) :
    historyParity Parity.blank blank_blockAligned u ⟨x, s⟩ =
      historyParity Parity.blank blank_blockAligned u ⟨x, s'⟩ := by
  rw [labelDifference_arcEntry u v hu hv h x s] at hs
  rw [labelDifference_arcEntry u v hu hv h x s'] at hs'
  rw [history_arcEntry u x s, history_arcEntry u x s']
  have hnb :=
    PlateauLastVisitSupportArcs.not_both_entry_sides_support_of_gap_three u v ρ hu hv huv h hρ hgap x
  rcases (entry_iff_pair (oddColour x) _).mp
      (arcEntry_entry (oddColour x) (tiling (lapIter u Parity.blank) x) s) with e | e <;>
    rcases (entry_iff_pair (oddColour x) _).mp
      (arcEntry_entry (oddColour x) (tiling (lapIter u Parity.blank) x) s') with e' | e'
  · rw [e, e']
  · rw [e] at hs
    rw [e'] at hs'
    exact absurd ⟨hs, hs'⟩ hnb
  · rw [e] at hs
    rw [e'] at hs'
    exact absurd ⟨hs', hs⟩ hnb
  · rw [e, e']

#print axioms returnMask_iff_exists_support_side_of_gap_three
#print axioms returnMask_support_is_one_arc_of_gap_three
#print axioms support_sides_history_eq_of_gap_three

end TurmiteLean.Highways.PlateauMaskVisitClassification
