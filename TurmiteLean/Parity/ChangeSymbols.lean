import TurmiteLean.Parity.AdmissibleChange
import TurmiteLean.Parity.VisitFlux

/-!
# The exact symbol difference of a label change (item 3)

Item 3 of the m6-collision-constraints commission (`docs/m6_collision_constraints_instruction_verbatim.md`):
unconditional finite symbol arithmetic, for ANY symbol field σ and ANY label change δ.

* `paritySign σ x` is ε_σ(x): 1 if `parity (σ x) = 0` and −1 otherwise. `changeContribution σ δ x` is
  D_σ,δ(x): ε_σ(x) if `changeMask δ x` and 0 otherwise (a classical `if` on the reviewed toggle mask, as in the
  reviewed `toggleOn`); `changeContribution_of` and `changeContribution_of_not` are its two cases.
* `flip0_val_sub`: the closed four-case table of the reviewed `flip0` — an even symbol rises by one, an odd one
  falls by one — with both representatives cast to `Int` before the subtraction.
* `changedField_val_sub`: (changedField σ δ x).val − (σ x).val = D_σ,δ(x) in `Int`, from the reviewed
  `changedField_of` and `changedField_of_not` (the reviewed `toggleOn_of`, `toggleOn_of_not`) and the table. No
  certificate, admissibility, actual-return, reflection or oddness hypothesis enters.
* `alternatingSum_sub` (a helper): the finite-sum subtraction identity of the reviewed `alternatingSum`, by
  induction through its unfolding lemmas. `alternatingSum_changedField_sub` lifts the exact difference along an
  arbitrary sequence of cells H : Nat → Cell; `column_changedField_sum_sub` and `row_changedField_sum_sub` are its
  canonical instances on the column interval (j, y₀ + a) and the row interval (x₀ + a, y), a < L.

Every identity is an equality in `Int` that keeps the factors (−1)^a of `alternatingSum`; no natural subtraction
occurs; L = 0 and arbitrary integer coordinates are included without a hypothesis.
-/

namespace TurmiteLean.Parity
open Classical

/-- **ε_σ(x)**: 1 if the parity of σ x is 0, and −1 otherwise. -/
def paritySign (σ : SymbolField) (x : Cell) : Int :=
  if parity (σ x) = 0 then 1 else -1

/-- **D_σ,δ(x)**: ε_σ(x) on the toggle mask of δ, and 0 off it. -/
noncomputable def changeContribution (σ : SymbolField) (δ : Labels) (x : Cell) : Int :=
  if changeMask δ x then paritySign σ x else 0

/-- `flip0` raises an even symbol by one and lowers an odd symbol by one (a closed four-case table over `Symbol`;
both representatives are cast to `Int` before the subtraction). -/
theorem flip0_val_sub : ∀ (a : Symbol), ((flip0 a).val : Int) - (a.val : Int) = (if parity a = 0 then 1 else -1) := by
  intro a
  revert a
  decide

/-- On the toggle mask the contribution is the parity sign. -/
theorem changeContribution_of : ∀ (σ : SymbolField) (δ : Labels) (x : Cell), changeMask δ x → changeContribution σ δ x = paritySign σ x :=
  fun _ _ _ h => ite_eq_left h

/-- Off the toggle mask the contribution is 0. -/
theorem changeContribution_of_not : ∀ (σ : SymbolField) (δ : Labels) (x : Cell), ¬ changeMask δ x → changeContribution σ δ x = 0 :=
  fun _ _ _ h => ite_eq_right h

/-- **Item 3, the exact symbol difference**: (changedField σ δ x).val − (σ x).val = D_σ,δ(x) in `Int`, for every
symbol field, label change and cell. -/
theorem changedField_val_sub : ∀ (σ : SymbolField) (δ : Labels) (x : Cell), ((changedField σ δ x).val : Int) - ((σ x).val : Int) = changeContribution σ δ x := by
  intro σ δ x
  by_cases h : changeMask δ x
  · rw [changedField_of (σ := σ) h, changeContribution_of σ δ x h]
    exact flip0_val_sub (σ x)
  · rw [changedField_of_not (σ := σ) h, changeContribution_of_not σ δ x h]
    exact Int.sub_self _

/-- **The finite-sum subtraction identity** (a helper): the alternating sum of a difference is the difference of
the alternating sums. -/
theorem alternatingSum_sub : ∀ (L : Nat) (f g : Nat → Int), alternatingSum L (fun a => f a - g a) = alternatingSum L f - alternatingSum L g := by
  intro L f g
  induction L with
  | zero =>
    rw [alternatingSum_zero, alternatingSum_zero, alternatingSum_zero, Int.sub_zero]
  | succ L ih =>
    rw [alternatingSum_succ, alternatingSum_succ, alternatingSum_succ, ih]
    show alternatingSum L f - alternatingSum L g + (-1 : Int) ^ L * (f L - g L) =
      alternatingSum L f + (-1 : Int) ^ L * f L - (alternatingSum L g + (-1 : Int) ^ L * g L)
    rw [Int.mul_sub]
    omega

/-- The exact symbol difference along an arbitrary sequence of cells H : Nat → Cell (a helper). -/
theorem alternatingSum_changedField_sub : ∀ (σ : SymbolField) (δ : Labels) (H : Nat → Cell) (L : Nat), alternatingSum L (fun a => ((changedField σ δ (H a)).val : Int)) - alternatingSum L (fun a => ((σ (H a)).val : Int)) = alternatingSum L (fun a => changeContribution σ δ (H a)) := by
  intro σ δ H L
  rw [← alternatingSum_sub]
  exact congrArg (alternatingSum L) (funext fun a => changedField_val_sub σ δ (H a))

/-- **Item 3, along a column**: over the canonical column interval (j, y₀ + a), a < L, the difference of the
alternating symbol sums is the alternating sum of the contributions. -/
theorem column_changedField_sum_sub : ∀ (σ : SymbolField) (δ : Labels) (L : Nat) (j y₀ : Int), alternatingSum L (fun a => ((changedField σ δ (j, y₀ + (a : Int))).val : Int)) - alternatingSum L (fun a => ((σ (j, y₀ + (a : Int))).val : Int)) = alternatingSum L (fun a => changeContribution σ δ (j, y₀ + (a : Int))) :=
  fun σ δ L j y₀ => alternatingSum_changedField_sub σ δ (fun a => (j, y₀ + (a : Int))) L

/-- **Item 3, along a row**: the same over the canonical row interval (x₀ + a, y), a < L. -/
theorem row_changedField_sum_sub : ∀ (σ : SymbolField) (δ : Labels) (L : Nat) (x₀ y : Int), alternatingSum L (fun a => ((changedField σ δ (x₀ + (a : Int), y)).val : Int)) - alternatingSum L (fun a => ((σ (x₀ + (a : Int), y)).val : Int)) = alternatingSum L (fun a => changeContribution σ δ (x₀ + (a : Int), y)) :=
  fun σ δ L x₀ y => alternatingSum_changedField_sub σ δ (fun a => (x₀ + (a : Int), y)) L

end TurmiteLean.Parity
