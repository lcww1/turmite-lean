import TurmiteLean.Parity.VisitFlux

/-!
# Symbols modulo four along finite intervals of the blank history (item 5(a))

Item 5(a) of the m6-finite-flux commission (`docs/m6_finite_flux_instruction_verbatim.md`). Prose notation as in
`VisitFlux.lean`.

* `blank_symbol_eq_increment_visitTotal`: σ_k(c) = `increment` (n_k(c)) — the stage symbol is the accumulated
  lap-visit count reduced modulo four — proved from the blank base (`blank` is 0 everywhere) and the `lapSymbols`
  recurrence (`lapIter_succ'`) by induction on k; `blank_symbol_val_eq_visitTotal_mod_four` is its `Fin.val` form.
* `alternatingSum_emod_four_congr` (a general helper, pure algebra): termwise congruence modulo four passes to the
  alternating sum.
* `column_symbol_flux_emod_four`, `row_symbol_flux_emod_four`: the modulo-four finite-interval identities for the
  symbols, retaining both boundary counter terms of `column_visit_flux` and `row_visit_flux`.

The congruences are equalities of `Int` remainders `_ % 4 = _ % 4` (`Int.emod`). No dynamical assumption enters.
-/

namespace TurmiteLean.Parity

/-- **Item 5(a)**: the stage symbol of the blank history is the accumulated lap-visit count reduced modulo four,
from the blank base and the `lapSymbols` recurrence. -/
theorem blank_symbol_eq_increment_visitTotal : ∀ (k : Nat) (c : Cell), lapIter k blank c = increment (blankVisitTotal k c) := by
  intro k c
  have hinc : ∀ a b : Nat, increment a + increment b = increment (a + b) := by
    intro a b
    apply Fin.ext
    show (a % 4 + b % 4) % 4 = (a + b) % 4
    omega
  induction k with
  | zero =>
    rw [blankVisitTotal_zero]
    rfl
  | succ k ih =>
    rw [lapIter_succ']
    show lapIter k blank c + increment (visitCount (lapIter k blank) c) = _
    rw [blankVisitTotal_succ, ← hinc (blankVisitTotal k c) (visitCount (lapIter k blank) c), ← ih]

/-- The `Fin.val` form: the value of σ_k(c) is n_k(c) % 4. -/
theorem blank_symbol_val_eq_visitTotal_mod_four : ∀ (k : Nat) (c : Cell), (lapIter k blank c).val = blankVisitTotal k c % 4 :=
  fun k c => congrArg Fin.val (blank_symbol_eq_increment_visitTotal k c)

/-- **Congruence of alternating sums** (a general helper, pure algebra): termwise congruence modulo four for every
a < L gives congruence of the two alternating sums. -/
theorem alternatingSum_emod_four_congr : ∀ (L : Nat) (f g : Nat → Int), (∀ a : Nat, a < L → f a % 4 = g a % 4) → alternatingSum L f % 4 = alternatingSum L g % 4 := by
  have hpow : ∀ n : Nat, (-1 : Int) ^ n = 1 ∨ (-1 : Int) ^ n = -1 := by
    intro n
    induction n with
    | zero => exact Or.inl (Int.pow_zero _)
    | succ n ihn =>
      rw [Int.pow_succ]
      rcases ihn with h | h
      · rw [h, Int.one_mul]
        exact Or.inr rfl
      · rw [h, Int.neg_one_mul, Int.neg_neg]
        exact Or.inl rfl
  intro L f g
  induction L with
  | zero =>
    intro _
    rw [alternatingSum_zero, alternatingSum_zero]
  | succ L ih =>
    intro h
    have ihL := ih (fun a ha => h a (by omega))
    have hL := h L (by omega)
    rw [alternatingSum_succ, alternatingSum_succ]
    rcases hpow L with hp | hp
    · rw [hp, Int.one_mul, Int.one_mul]
      omega
    · rw [hp, Int.neg_one_mul, Int.neg_one_mul]
      omega

/-- **Item 5(a), along a column**: the alternating symbol sum is, modulo four, the two-boundary counter expression
of `column_visit_flux`. -/
theorem column_symbol_flux_emod_four : ∀ (k L : Nat) (j y₀ : Int), alternatingSum L (fun a => ((lapIter k blank (j, y₀ + (a : Int))).val : Int)) % 4 = ((countersIter k blank zeroCounters ⟨(j, y₀), Side.south⟩ : Int) - (-1 : Int) ^ L * (countersIter k blank zeroCounters ⟨(j, y₀ + (L : Int)), Side.south⟩ : Int)) % 4 := by
  intro k L j y₀
  rw [← column_visit_flux k L j y₀]
  exact alternatingSum_emod_four_congr L _ _ (fun a _ => by
    show ((lapIter k blank (j, y₀ + (a : Int))).val : Int) % 4 =
      ((blankVisitTotal k (j, y₀ + (a : Int)) : Nat) : Int) % 4
    rw [blank_symbol_val_eq_visitTotal_mod_four]
    omega)

/-- **Item 5(a), along a row**: the alternating symbol sum is, modulo four, the two-boundary counter expression of
`row_visit_flux`. -/
theorem row_symbol_flux_emod_four : ∀ (k L : Nat) (x₀ y : Int), alternatingSum L (fun a => ((lapIter k blank (x₀ + (a : Int), y)).val : Int)) % 4 = ((countersIter k blank zeroCounters ⟨(x₀, y), Side.west⟩ : Int) - (-1 : Int) ^ L * (countersIter k blank zeroCounters ⟨(x₀ + (L : Int), y), Side.west⟩ : Int)) % 4 := by
  intro k L x₀ y
  rw [← row_visit_flux k L x₀ y]
  exact alternatingSum_emod_four_congr L _ _ (fun a _ => by
    show ((lapIter k blank (x₀ + (a : Int), y)).val : Int) % 4 =
      ((blankVisitTotal k (x₀ + (a : Int), y) : Nat) : Int) % 4
    rw [blank_symbol_val_eq_visitTotal_mod_four]
    omega)

end TurmiteLean.Parity
