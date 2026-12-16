import TurmiteLean.Parity.CreditIntervals

/-! Piece 194 of the gap at opening area 3,830,724. It suffices
to supply the single sites of one row, without the double sites or
their clocks. All coordinates use positive y northwards. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit

def slice (x : Int) : Bool := decide (x = -11 ∨ x = -6 ∨ x = -2 ∨ x = 1)

private theorem clear {f : Cell → Bool} {x : Cell} {d : Side}
    (h : ∀ j, 0 < j → f (move x d j) = false) : ¬ OddRay f x d := by
  rintro ⟨m,p⟩
  have none (v : Cell) (k : Nat) (out : ∀ j, 0 < j → f (move v d j) = false) :
      ray f v d k = false := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      have first : f (neighbour v d) = false := out 1 (by decide)
      rw [ray,first,ih (neighbour v d) (fun j _ => out (j+1) (by omega))]
      rfl
  have := p m (Nat.le_refl _)
  rw [none _ _ h] at this
  contradiction

private theorem horizontal (x : Int) (j : Nat) :
    move (x,-2) .east j = (x+j,-2) ∧ move (x,-2) .west j = (x-j,-2) := by
  induction j generalizing x with
  | zero => simp [move]
  | succ j ih =>
    rw [move,move]
    simp [neighbour,(ih _).1,(ih _).2]
    <;> omega

theorem four_singles {σ : SymbolField} (lap : Lap σ)
    (row : ∀ x, changed σ (x,-2) = slice x) :
    visitCount σ (0,-2) = 2 ∧ visitCount σ (-9,-2) = 2 ∧ visitCount σ (-5,-2) = 0 := by
  have first : changed σ (-11,-2) = true := by rw [row]; decide
  have last : changed σ (1,-2) = true := by rw [row]; decide
  have left : ¬ OddRay (changed σ) (-11,-2) .west := by
    apply clear
    intro j hj
    rw [(horizontal _ _).2,row]
    simp only [slice,decide_eq_false_iff_not]
    omega
  have right : ¬ OddRay (changed σ) (1,-2) .east := by
    apply clear
    intro j hj
    rw [(horizontal _ _).1,row]
    simp only [slice,decide_eq_false_iff_not]
    omega
  have supplier := interval lap _ .west last right 1 (by decide) (by
    intro k hk le
    rw [(horizontal _ _).2,row]
    simp only [slice,decide_eq_false_iff_not]
    omega)
  have centre := interval lap _ .east first left 2 (by decide) (by
    intro k hk le
    rw [(horizontal _ _).1,row]
    simp only [slice,decide_eq_false_iff_not]
    omega)
  have prev : visitCount σ (-7,-2) = 2 := interval lap _ .east first left 4 (by decide) (by
    intro k hk le
    rw [(horizontal _ _).1,row]
    simp only [slice,decide_eq_false_iff_not]
    omega)
  have incoming : OddRay (changed σ) (-6,-2) .west := by
    rw [oddRay_iff lap]
    change port σ (neighbour (-7,-2) .east) Side.east.opposite = true
    rw [across]
    rw [opposite_sum σ _ .east] at prev
    cases h : port σ (-7,-2) .east <;>
      cases j : port σ (-7,-2) Side.east.opposite <;> simp_all
  have hole := empty_interval lap (-6,-2) .east (by rw [row]; decide) incoming 1 (by decide)
    (by intro k hk le; rw [(horizontal _ _).1,row]; simp only [slice,decide_eq_false_iff_not]; omega)
  exact ⟨supplier,centre,hole⟩

/-- One credit for the first-ring site immediately north of the
centre, inferred without a positive count or a clock at the destination. -/
theorem piece194 {σ : SymbolField} {hb : BlockAligned σ} {a n i : Nat} {os : List Offer}
    (inside : Inside σ hb a n i)
    (row : ∀ x, mask σ i (x,-2) = slice x)
    (supplier : (0,-2) ∈ (active σ a n os).flatMap Offer.sites)
    (core : Core (departureCount σ a n) (-9,-2))
    (low : departureCount σ a n (-9,-1) ≤ 32) :
    Exposes σ hb a n os i (-9,-1) := by
  simp only [masks] at row
  obtain ⟨s,b,_⟩ := four_singles (stageLap σ hb.finiteRotorSupport i) row
  obtain ⟨t,u,h⟩ := (twice_iff inside _).mpr b
  exact ⟨⟨_,supplier,(twice_iff inside _).mpr s⟩,(-9,-2),t,u,h,
    ⟨.north,rfl⟩,low,.inl core⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit
