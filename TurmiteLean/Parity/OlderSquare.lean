import TurmiteLean.Parity.OlderAssignment

/-! Two sufficient estimates for the older part of the boundary gain.
The weights were chosen on the original sixty-billion-step census.
Neither estimate is assumed of the dynamics. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older

open Excursion

private theorem nonneg (z : Int) : 0 ≤ z*z := by
  rcases Int.le_total 0 z with h|h
  · exact Int.mul_nonneg h h
  · rw [show z*z = -z * -z by grind]
    exact Int.mul_nonneg (by omega) (by omega)

/-- The slack is (m - 64r)². -/
theorem distinct_weight (m r : Nat) :
    64*((m+r)*(m+r)) ≤ 65*(m*m+64*(r*r)) := by
  have := nonneg ((m : Int)-64*r)
  have eq : 64*((↑(m+r) : Int)*↑(m+r)) +
      ((m : Int)-64*r)*(m-64*r) = 65*((m : Int)*m+64*(r*r : Int)) := by grind
  omega

/-- The slack is (3l - 4h)². -/
theorem frequency_weight (l h : Nat) :
    12*((l+h)*(l+h)) ≤ 7*(3*(l*l)+4*(h*h)) := by
  have := nonneg (3*(l : Int)-4*h)
  have eq : 12*((↑(l+h) : Int)*↑(l+h)) +
      (3*(l : Int)-4*h)*(3*l-4*h) = 7*(3*((l : Int)*l)+4*(h*h : Int)) := by grind
  omega

/-- Any complete assignment suffices. Minimising reuse is optional. -/
theorem of_distinct (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event)) (s : Nat) (xs : List Cell)
    (draw : Draw (offers start S ks bs) xs) :
    let v := sumAge false start S ks bs
    let m := xs.eraseDups.length
    let r := xs.length - m
    325*(m*m + 64*(r*r)) ≤ 704*s → 5*(v*v) ≤ 11*s := by
  intro v m r test
  have le : m ≤ xs.length :=
    List.Nodup.length_le_of_subset (distinct_keys xs) (fun _ h => List.mem_eraseDups.mp h)
  have eq : v = m+r := by
    have h : xs.length = v := draw.size.trans (offer_value start S ks bs)
    unfold r
    omega
  rw [eq]
  have := distinct_weight m r
  omega

theorem of_frequency (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event)) (s : Nat) (test : Cell → Bool) :
    let os := offers start S ks bs
    let v := sumAge false start S ks bs
    let l := value (os.map (restrict test))
    let h := heavyCost test os
    35*(3*(l*l)+4*(h*h)) ≤ 132*s → 5*(v*v) ≤ 11*s := by
  intro os v l h fit
  have eq : v = l+h := (offer_value start S ks bs).symm.trans (restricted_balance test os)
  rw [eq]
  have := frequency_weight l h
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older
