import Lean
import MirrorProbability
open MeasureTheory TurmiteLean.Highways TurmiteLean.EvenDilation
open TurmiteLean.Redraw TurmiteLean.Redraw.Probability
open scoped ENNReal

/- This check is intentionally isolated from GridComparison. Re-type the
statements with no outside percolation assumption, then inspect the environment. -/
example {v : Word} (V : Both v) (a : ℕ) (ha : a < size v) :
    ∀ᵐ p ∂physicalLaw V a, ∀ t, p t = home → ∃ n, 0 < n ∧ p (t+n) = home :=
  recurrence V a ha

example {v : Word} (V : Both v) (a : ℕ) (ha : a < size v) :
    ∀ᵐ p ∂physicalLaw V a, ∀ m, ∃ t, m ≤ t ∧ p t = home :=
  unbounded_returns V a ha

example {v : Word} (V : Both v) (a : ℕ) (ha : a < size v)
    (free : tag v a = none) (fair : Ports.Balanced v) (m : ℕ) :
    ∫⁻ p, Ports.duration (2*m) p ∂physicalLaw V a = ∞ :=
  Ports.odd_infinite V ha free fair m

example {v : Word} (V : Both v) (a : ℕ) (ha : a < size v) (locked : tag v a ≠ none) :
    ∀ᵐ p ∂physicalLaw V a, Recurrent p :=
  shifted V a ha locked

#print axioms Ports.Strip.edited_half_plane
#print axioms recurrence
#print axioms unbounded_returns
#print axioms shifted
#print axioms Ports.odd_infinite

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in [``Ports.Strip.edited_half_plane, ``recurrence, ``unbounded_returns,
            ``shifted, ``Ports.odd_infinite] do
    for ax in (← collectAxioms n) do
      unless allowed.contains ax do throwError "unexpected axiom {ax} in {n}"
  for n in [`TurmiteLean.Redraw.Probability.Harris,
            `TurmiteLean.Redraw.Probability.Square.Nonpercolation,
            `TurmiteLean.Redraw.Probability.Square.recurrence_on_grid] do
    if env.contains n then throwError "unexpected import of {n}"
  if env.header.moduleNames.contains `GridComparison then throwError "comparison was imported"
  IO.println "Standalone recurrence checked. No grid comparison imported."
