import Horizon

namespace WordAnt.Horizon

/-- Clearing denominators in the growth estimate with base 29/26. -/
theorem growth (n : ℕ) :
    2206 * 29^n ≤ (9 * need (n+1) + 213 * (n+1) + 1984) * 26^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have step : 29 * (9 * need (n+1) + 213 * (n+1) + 1984) ≤
        26 * (9 * need (n+1+1) + 213 * (n+1+1) + 1984) := by
      have e : need (n+1+1) = need (n+1) + 4 * ((3 * need (n+1) + 71 * (n+1) + 227) / 104) - 3 := by
        rw [need,ite_eq_right (by omega)]
      omega
    calc
      _ = 29 * (2206 * 29^n) := by ring
      _ ≤ 29 * ((9 * need (n+1) + 213 * (n+1) + 1984) * 26^n) := Nat.mul_le_mul_left _ ih
      _ = 29 * (9 * need (n+1) + 213 * (n+1) + 1984) * 26^n := by ring
      _ ≤ 26 * (9 * need (n+1+1) + 213 * (n+1+1) + 1984) * 26^n := Nat.mul_le_mul_right _ step
      _ = _ := by ring

end WordAnt.Horizon
#print axioms WordAnt.Horizon.growth

namespace WordAnt.Horizon
/-- A time bound with the same exponential rate, stated entirely in naturals. -/
theorem deadlineGrowth (n : ℕ) :
    11030 * 29^n ≤ (18 * deadline (n+1) + 1038 * (n+1) + 9866) * 26^n := by
  have h : 5 * (9 * need (n+1) + 213 * (n+1) + 1984) ≤
      18 * deadline (n+1) + 1038 * (n+1) + 9866 := by
    unfold deadline
    omega
  calc
    _ = 5 * (2206 * 29^n) := by ring
    _ ≤ 5 * ((9 * need (n+1) + 213 * (n+1) + 1984) * 26^n) :=
      Nat.mul_le_mul_left _ (growth n)
    _ = 5 * (9 * need (n+1) + 213 * (n+1) + 1984) * 26^n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h
end WordAnt.Horizon
#print axioms WordAnt.Horizon.deadlineGrowth
