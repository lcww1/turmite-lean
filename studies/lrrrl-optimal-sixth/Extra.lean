import Proof
namespace Nine.Extra

def bonus (i r t : Nat) : Nat :=
  if i == 0 && r == 0 && t == 5 then 1 else 0

def check (f : Role) (T : Nat → Nat) (n k : Nat) : Nat → State → Nat → Nat → Nat → Bool
 | 0, _, _, _, _ => false
 | gas+1, s, i, r, q =>
   let v := step s i r
   let b := q + (pay f i r (s i).t + bonus i r (s i).t)
   !within f v ||
   (if more (s i).t r then check f T n k gas v ((i+1)%4) (r+1) b
    else decide (k < n) && same v (T k) && decide (b ≤ price (T k)))

def test (f : Role) (T : Nat → Nat) (n j : Nat) :=
  let z := T j
  (!done (read z) || decide (price z ≤ 6)) &&
  (List.range 4).all fun i => check f T n (dest z i) 5 (read z) i 0 (price z)
def Part (f : Role) (T : Nat → Nat) (n a b : Nat) :=
  ∀ j, a ≤ j → j < b → test f T n j = true

theorem part {f T n a b} (p : (List.range' a (b-a)).all (test f T n) = true) :
    Part f T n a b := by
  intro j x y
  exact List.all_eq_true.mp p j (by simp only [List.mem_range']; exact ⟨j-a,by omega,by omega⟩)

theorem combine {f T n a b c} (l : Part f T n a b) (r : Part f T n b c) :
    Part f T n a c := by
  intro j x y
  by_cases h : j < b
  · exact l j x h
  · exact r j (by omega) y

end Nine.Extra
