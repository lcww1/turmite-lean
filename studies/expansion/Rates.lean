import Expansion

namespace Expansion

/-- Denominator d. For any precision k > 0, eventually the error of
F(t)/t from a/d is at most 1/(k*d). This also allows k = 0. -/
def Rate (F : Nat → Nat) (a d : Nat) : Prop :=
  0 < d ∧ ∀ k : Nat, ∃ T : Nat, ∀ t, T ≤ t →
    k*(d*F t) ≤ k*(a*t)+t ∧ k*(a*t) ≤ k*(d*F t)+t

variable (r : Law)

private theorem absorb (k u v n : Nat) (h : k*(u+v)+1 ≤ n) :
    k*(u*n+v) ≤ n*n := by
  have e : u*n+v ≤ (u+v)*n := by
    rw [Nat.add_mul]
    have := Nat.le_mul_of_pos_right v (show n>0 by omega)
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ e)
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))

private theorem early (n : Nat) : r.curve*n*n ≤ r.time n := by
  unfold Law.time
  rw [Nat.mul_add, Nat.mul_comm n (r.curve*n)]
  omega

/-- The same argument applies to area and to squared radius. A fixed finite
hole is allowed at the lower end. Both bounds must cover every physical time. -/
theorem Law.squeeze (F : Nat → Nat) (m s c hole : Nat)
    (bands : ∀ n t, r.time n ≤ t → t < r.time (n+1) →
      m*(s*n)*(s*n) ≤ F t + hole ∧ F t ≤ m*(s*n+c)*(s*n+c)) :
    Rate F (m*s*s) r.curve := by
  refine ⟨r.growing, ?_⟩
  intro k
  let a := m*s*s
  let u := 2*r.curve*m*s*c
  let v := r.curve*m*c*c
  let w := a*(r.linear+2*r.curve)
  let z := a*(r.start+r.linear+r.curve)+r.curve*hole
  let N := k*(u+v)+k*(w+z)+1
  refine ⟨r.time N,?_⟩
  intro t ht
  have ht' := r.mono (Nat.zero_le N)
  rw [r.zero] at ht'
  obtain ⟨n,lo,hi⟩ := r.locate (Nat.le_trans ht' ht)
  have hn : N ≤ n := by
    apply Classical.byContradiction
    intro h
    have := r.mono (show n+1 ≤ N by omega)
    omega
  have b := Nat.le_trans (early r n) lo
  have cn := Nat.le_mul_of_pos_left n r.growing
  have n2 := Nat.le_trans (Nat.mul_le_mul_right n cn) b
  have err₁ := Nat.le_trans (absorb k u v n (by unfold N at hn; omega)) n2
  have err₂ := Nat.le_trans (absorb k w z n (by unfold N at hn; omega)) n2
  obtain ⟨L,H⟩ := bands n t lo hi
  constructor
  · have one : r.curve * F t ≤ a*t + (u*n+v) := by
      apply Nat.le_trans (Nat.mul_le_mul_left r.curve H)
      have alg : r.curve * (m*(s*n+c)*(s*n+c)) =
          a*(r.curve*n*n)+(u*n+v) := by unfold a u v; grind
      rw [alg]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left a b) _
    have := Nat.mul_le_mul_left k one
    rw [Nat.mul_add] at this
    exact Nat.le_trans this (Nat.add_le_add_left err₁ _)
  · have two : a*t ≤ r.curve * F t + (w*n+z) := by
      apply Nat.le_trans (Nat.mul_le_mul_left a (Nat.le_of_lt hi))
      have alg : a*r.time (n+1) + r.curve*hole =
          r.curve*(m*(s*n)*(s*n)) + (w*n+z) := by
        unfold w z a Law.time
        grind
      have e := Nat.mul_le_mul_left r.curve L
      rw [Nat.mul_add] at e
      omega
    have := Nat.mul_le_mul_left k two
    rw [Nat.mul_add] at this
    exact Nat.le_trans this (Nat.add_le_add_left err₂ _)
end Expansion
