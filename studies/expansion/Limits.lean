import SquareA
import SquareB
import SquareC

namespace StripMotion
open StripGeometry
/-- Reciprocal rates for both observables, with one threshold per precision. -/
def precision (w : Word) (d e : Nat) :=
  ∀ k : Nat, ∃ T, ∀ t ≥ T,
    let sites := (history w t).length
    let r := radius w t
    (k*(d*sites) ≤ k*t+t ∧ k*t ≤ k*(d*sites)+t) ∧
    (k*(e*(r*r)) ≤ k*t+t ∧ k*t ≤ k*(e*(r*r))+t)

private theorem reduce {w : Word} {d e a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (p : Expansion.Rate (area w) a (a*d))
    (q : Expansion.Rate (fun t => radius w t * radius w t) b (b*e)) :
    precision w d e := by
  have divide (n f t k z : Nat) (p : 0 < n)
      (h : k*(n*f*z) ≤ k*(n*t)+t ∧ k*(n*t) ≤ k*(n*f*z)+t) :
      k*(f*z) ≤ k*t+t ∧ k*t ≤ k*(f*z)+t := by
    have h1 : k*(n*f*z) = n*(k*(f*z)) := by grind
    have h2 : k*(n*t) = n*(k*t) := by grind
    rw [h1,h2] at h
    have h3 := Nat.le_mul_of_pos_left t p
    constructor <;> apply Nat.le_of_mul_le_mul_left _ p <;> rw [Nat.mul_add] <;> omega
  intro k
  obtain ⟨g,hg⟩ := p.2 k
  obtain ⟨h,hh⟩ := q.2 k
  refine ⟨max g h, fun t ht => ?_⟩
  exact ⟨divide a d t k _ ha (hg t (by omega)),divide b e t k _ hb (hh t (by omega))⟩

theorem limits : precision LLLLLRLL.word 12 48 ∧ precision LLLLRLLL.word 10 40 ∧
    precision LRRRLLLR.word 2 8 :=
  ⟨reduce (a:=16) (b:=4) (by decide) (by decide) LLLLLRLL.discoveries LLLLLRLL.squared_radius,
   reduce (a:=16) (b:=4) (by decide) (by decide) LLLLRLLL.discoveries LLLLRLLL.squared_radius,
   reduce (a:=4) (b:=1) (by decide) (by decide) LRRRLLLR.discoveries LRRRLLLR.squared_radius⟩

end StripMotion
