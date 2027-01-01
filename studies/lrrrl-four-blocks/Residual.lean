import Pools
namespace Four
def incident (s : Nat) (p : Place) :=
  if s == p.1.a || s == p.1.b then avg s p else 0

theorem incident_eq (s : Nat) (p : Place) : incident s p = avg s p := by
  unfold incident
  split
  · rfl
  next h =>
    simp at h
    have az (l : Trace) : arrivals s l p = 0 := by
      induction l with
      | nil => rfl
      | cons e l ih =>
        change hit s p e + arrivals s l p = 0
        simp [hit,h.1,h.2,ih]
    unfold avg
    generalize pool s = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [weighted,List.map_cons,List.sum_cons,az,Int.mul_zero,Int.zero_add] at ih ⊢
      exact ih

def err (p : Place) := 137952 - total (fun s => incident s p)
def residualOK (c : Contact) := (List.range c.n).all fun t =>
  decide (-792 ≤ err (c,t) ∧ err (c,t) ≤ 792)
end Four
