import TurmiteLean.Parity.CreditLaps

/-! A one-sided way to certify an entire region of doubles. The
outer parity at a single site determines which way to enter. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit

variable {σ : SymbolField}

/-- Starting just after x, the two ports of every unchanged cell
in the run have the same occupancy as the outgoing side at x. -/
theorem run_count (x : Cell) (d : Side) (m : Nat) (length : 0 < m)
    (gap : ∀ k, 0 < k → k ≤ m → changed σ (move x d k) = false) :
    visitCount σ (move x d m) = 2*(port σ x d).toNat := by
  induction m generalizing x with
  | zero => omega
  | succ m ih =>
    have h : changed σ (neighbour x d) = false := gap 1 (by omega) (by omega)
    rw [toggle σ _ d,across] at h
    have same : port σ (neighbour x d) d = port σ x d := by simpa using h
    rw [move]
    by_cases empty : m = 0
    · rw [empty,move,opposite_sum σ _ d,across,same]
      omega
    · rw [ih (neighbour x d) (by omega) (fun k _ _ => gap (k+1) (by omega) (by omega)),same]

/-- Starting from an odd-ranked single, counted from the end
opposite to d, every site before the next single is double. -/
theorem interval (lap : Lap σ) (x : Cell) (d : Side)
    (single : changed σ x = true) (outside : ¬ OddRay (changed σ) x d.opposite)
    (m : Nat) (length : 0 < m)
    (gap : ∀ k, 0 < k → k ≤ m → changed σ (move x d k) = false) :
    visitCount σ (move x d m) = 2 := by
  rw [oddRay_iff lap] at outside
  rw [toggle σ x d] at single
  rw [run_count x d m length gap]
  cases a : port σ x d.opposite <;> cases b : port σ x d <;> simp_all

/-- An even-ranked single starts an empty run. The distances to
the two nearest singles alone do not certify a double. -/
theorem empty_interval (lap : Lap σ) (x : Cell) (d : Side)
    (single : changed σ x = true) (outside : OddRay (changed σ) x d.opposite)
    (m : Nat) (length : 0 < m)
    (gap : ∀ k, 0 < k → k ≤ m → changed σ (move x d k) = false) :
    visitCount σ (move x d m) = 0 := by
  rw [oddRay_iff lap] at outside
  rw [toggle σ x d,outside] at single
  rw [run_count x d m length gap]
  cases h : port σ x d <;> simp_all

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit
