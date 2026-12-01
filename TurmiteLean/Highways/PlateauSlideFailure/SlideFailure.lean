import TurmiteLean.Highways.PlateauTerminalSliding.Terminal
import TurmiteLean.Parity.DecisionDomains

/-!
# Failure of the immediate two-step slide (new module)

New in the M2 milestone of 2026-12-01 that formalises F2 and F3 of section B9 of
`docs/m2_verifier_repair_terminal_contact_report.md`; this module formalises F3, in two forms. It changes no existing
module, definition or theorem statement. It imports `TurmiteLean.Highways.PlateauTerminalSliding.Terminal` (and
through it `Slide`, `Witnesses`, `ShiftedData`, the stopped shadow and `Contact` of the first-single-pass milestone
and the plateau-separation shadow module) and `TurmiteLean.Parity.DecisionDomains`; it does not import `MaskArcs`.

**Setting.** For return indices `u` and `v` of the blank start write σ_r = `lapIter r Parity.blank`,
M = `returnMask u v` (the ORIGINAL return mask, in both directions of the equivalence), and let ρ be the least
single-pass offset (`FirstSinglePass u v ρ`).

**What is proved.**
* `two_step_slide_fails_iff` (F3, order-free form): for odd `u` and `v` with `BlankReturnDataEq u v` and
  `FirstSinglePass u v ρ`, with no comparison between `u` and `v`, the complete data of the immediate successor pair
  (u + 2, v + 2) differ exactly when some cell of M lies in `Node7Domain Parity.blank u` or in
  `Node11Domain Parity.blank u`. Both decision domains are taken at the base return `u`: the node-7 domain asks for
  a single pass by the lap at `u + 3`, no pass by the lap at `u + 2` and exclusion from `K2 Parity.blank u`; the
  node-11 domain asks for a cell of a companion attached by the lap at `u + 3`, off the origin curves of the laps at
  `u + 2` and `u + 3`, and exclusion from `K2 Parity.blank u`.
* `two_step_slide_fails_iff_of_lt` (F3, ordered form): the same equivalence for odd `u < v` with
  `BlankReturnDataEq u v`. Its statement exposes no ρ and no `FirstSinglePass`; the least offset is supplied by
  `firstSinglePass_exists`.

**How (the commission's route).** Forward, through `terminal_alternatives`. At ρ = 3 an actual contact cell taken
from `FirstSinglePass` (a `SinglePass` cell at the offset 3) is passed once by the lap at `u + 3`, lies off the origin
curve of the lap at `u + 2` (`returnMask_off_origin_curves`) and off `K2 Parity.blank u` (`original_mask_avoids_K2`):
the node-7 domain. For 4 ≤ ρ the alternative's mask cell on a companion attached by the lap at `u + 3` lies off the
origin curves of the laps at `u + 2` and `u + 3` (`zero_below`) and off `K2 Parity.blank u`
(`original_mask_avoids_K2`): the node-11 domain. Reverse, against `two_step_slide_iff`. A node-7 cell is a single
pass at the offset 3, so the minimality of ρ and `firstSinglePass_three_le` force ρ = 3, which fails the criterion's
clause `4 ≤ ρ`. A node-11 cell is a mask cell on a companion attached by the lap at `u + 3`, against the criterion's
avoidance clause. The two branches stay an ordinary disjunction.

**Inherited, not reproved.** `SinglePass`, `FirstSinglePass`, `firstSinglePass_exists` and
`firstSinglePass_three_le` (`Contact`); `zero_below` (`StoppedShadow`); the definition `returnMask` and the theorem
`returnMask_off_origin_curves` (plateau-separation shadow module); `original_mask_avoids_K2` (`ShiftedData`);
`two_step_slide_iff` (`Slide`); `terminal_alternatives` (`Terminal`); `Node7Domain`, `Node11Domain`, `PiDomain`,
`K2`, `GammaCells`, `AttachedCells` and `passCount` (`DecisionDomains`); `GammaCell`, `CompanionCell` and
`not_gammaCell_iff` (`Companions`); `lapIter` (`Transport`); `BlankReturnDataEq` (`ReturnDataBridge`).

**Both theorems are CONDITIONAL on a collision**: each assumes `u % 2 = 1`, `v % 2 = 1` and `BlankReturnDataEq u v`;
the order-free form also assumes `FirstSinglePass u v ρ`, the ordered form `u < v`. There are no helpers in this
module.

**Still open, and outside this milestone.** Whether any collision exists, odd blank-return injectivity and
determination remain open; nothing here says that a collision exists or that none exists. F3 is a conditional local
result about the immediate successor pair (u + 2, v + 2) only. Outside this milestone: the component K obstruction
and the shared-anchor-E audit. Offsets are added to the variable indices `u` and `v` only; no stage is evaluated at
a concrete index.
-/

namespace TurmiteLean.Highways.PlateauSlideFailure
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauTerminalSliding

/-- **F3 of section B9, order-free form: failure of the immediate two-step slide.** For odd returns `u` and `v` of
the blank start with equal data and least single-pass offset `ρ`, with no comparison between `u` and `v`, the
complete data of the pair (u + 2, v + 2) differ exactly when some cell of the original return mask `returnMask u v`
lies in the node-7 decision domain or in the node-11 decision domain, both taken at the base return `u`. -/
theorem two_step_slide_fails_iff (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) :
    ((¬ BlankReturnDataEq (u + 2) (v + 2)) ↔
      ∃ x : Cell, returnMask u v x ∧
        (Node7Domain Parity.blank u x ∨ Node11Domain Parity.blank u x)) := by
  constructor
  · -- Forward, through `terminal_alternatives`.
    intro hnd
    rcases terminal_alternatives u v ρ hu hv h hρ hnd with ⟨e3, _⟩ | ⟨g4, x, hx, hc⟩
    · -- ρ = 3: an actual `SinglePass` cell of `FirstSinglePass` lies in the node-7 domain at `u`.
      obtain ⟨x, hx, hpass⟩ := hρ.1
      rw [e3] at hpass
      refine ⟨x, hx, Or.inl ⟨hpass, ?_, original_mask_avoids_K2 u v hu hv h x hx⟩⟩
      exact (returnMask_off_origin_curves u v hu hv h x hx).2.2.1
    · -- 4 ≤ ρ: the alternative's mask cell on a companion of the lap at `u + 3` lies in the node-11 domain at `u`.
      have e : u + 2 + 1 = u + 3 := by omega
      refine ⟨x, hx, Or.inr ⟨⟨?_, ?_, ?_⟩, original_mask_avoids_K2 u v hu hv h x hx⟩⟩
      · show CompanionCell (lapIter (u + 2 + 1) Parity.blank) x
        rw [e]
        exact hc
      · exact (not_gammaCell_iff (lapIter (u + 2) Parity.blank) x).mpr
          (zero_below u v ρ hu hv h hρ 2 (by omega) x hx)
      · show ¬ GammaCell (lapIter (u + 2 + 1) Parity.blank) x
        rw [e]
        exact (not_gammaCell_iff (lapIter (u + 3) Parity.blank) x).mpr
          (zero_below u v ρ hu hv h hρ 3 (by omega) x hx)
  · -- Reverse, against `two_step_slide_iff`.
    rintro ⟨x, hx, h7 | h11⟩ hd
    · -- Node 7: a single pass at the offset 3; minimality and `firstSinglePass_three_le` force ρ = 3.
      have hs : SinglePass u v 3 x := ⟨hx, h7.1⟩
      have le3 : ρ ≤ 3 := Nat.le_of_not_gt (fun hgt => hρ.2 3 hgt x hs)
      have e3 : ρ = 3 := Nat.le_antisymm le3 (firstSinglePass_three_le u v ρ hu hv h hρ)
      have ge4 : 4 ≤ ρ := ((two_step_slide_iff u v ρ hu hv h hρ).mp hd).1
      rw [e3] at ge4
      exact absurd ge4 (by omega)
    · -- Node 11: a mask cell on a companion of the lap at `u + 3`, against the avoidance clause.
      have e : u + 2 + 1 = u + 3 := by omega
      have hc : CompanionCell (lapIter (u + 2 + 1) Parity.blank) x := h11.1.1
      rw [e] at hc
      exact ((two_step_slide_iff u v ρ hu hv h hρ).mp hd).2 x hx hc

/-- **F3 of section B9, ordered form.** For odd returns `u < v` of the blank start with equal data, the complete data
of the pair (u + 2, v + 2) differ exactly when some cell of the original return mask `returnMask u v` lies in the
node-7 decision domain or in the node-11 decision domain, both taken at the base return `u`. No least single-pass
offset appears in the statement: `firstSinglePass_exists` supplies it, and the order-free form does the rest. -/
theorem two_step_slide_fails_iff_of_lt (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) :
    ((¬ BlankReturnDataEq (u + 2) (v + 2)) ↔
      ∃ x : Cell, returnMask u v x ∧
        (Node7Domain Parity.blank u x ∨ Node11Domain Parity.blank u x)) := by
  obtain ⟨ρ, hρ, _⟩ := firstSinglePass_exists u v hu hv huv h
  exact two_step_slide_fails_iff u v ρ hu hv h hρ

#print axioms two_step_slide_fails_iff
#print axioms two_step_slide_fails_iff_of_lt

end TurmiteLean.Highways.PlateauSlideFailure
