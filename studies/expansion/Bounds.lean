import Shell
namespace StripMotion
open StripGeometry Expansion

/-- The reference rectangle contains the origin. The enlarged reference
rectangle fits strictly inside the radius c box. -/
structure Frame (p : Plan) (m : Int) (c : Nat) : Prop where
  origin : p.left ≤ 0 ∧ 0 ≤ p.right ∧ p.low ≤ 0 ∧ 0 ≤ p.high
  bounds : -(c:Int) < p.left-m ∧ p.right+m < c ∧ -(c:Int) < p.low-m ∧ p.high+m < c

namespace Square
variable {w : Word} {p : Plan} {r : Law} {s c : Nat}
variable {f : StripMotion.Certificate p (raw w.cyclic)}
variable (h : Square r f) (sc : p.step = (s:Int)) (b : Frame p f.margin c)
include h sc b

private theorem above {t n : Nat} (ht : t < r.time (n+1)) {i : Nat} (hi : i ≤ t) :
    location w i ∈ box (s*n+c) := by
  have off := h.confined n (Nat.lt_of_le_of_lt hi ht)
  have := b.bounds
  rw [in_box]
  unfold Plan.Exterior span at off
  rw [sc,Int.mul_comm] at off
  simp only [Int.natCast_add,Int.natCast_mul]
  omega

theorem radius_rate (offset : 0 ≤ r.offset) :
    Rate (fun t => radius w t * radius w t) (s*s) r.curve := by
  have claim := r.squeeze (fun t => radius w t * radius w t) 1 s c 0
  simp only [Nat.one_mul,Nat.add_zero] at claim
  apply claim
  intro n t lo hi
  have high : radius w t ≤ s*n+c := by
    apply radius_bound.mpr
    intro i l
    have a := in_box.mp (h.above sc b hi l)
    unfold dist
    omega
  have low : s*n ≤ radius w t := by
    have atCut := radius_bound.mp (Nat.le_refl (radius w t)) (r.time n) lo
    have e := h.circuit.sample n
    change (location w (r.time n)).2 = r.point n at e
    unfold Expansion.Law.point at e
    rw [← h.step,sc] at e
    unfold dist at atCut
    rw [e] at atCut
    have : ((s*n:Nat):Int) = (s:Int)*n := by simp
    omega
  exact ⟨Nat.mul_le_mul low low,Nat.mul_le_mul high high⟩

theorem area_rate (g : Cover f) :
    Rate (area w) (2*s*(2*s)) r.curve := by
  have claim := r.squeeze (area w) 1 (2*s) (2*c) (box c).length
  simp only [Nat.one_mul] at claim
  apply claim
  intro n t lo hi
  have high : history w t ⊆ box (s*n+c) := by
    intro z hz
    obtain ⟨i,l,rfl⟩ := visited.mp hz
    exact h.above sc b hi l
  have low : box (s*n) ⊆ history w t ++ box c := by
    intro z hz
    have a := in_box.mp hz
    rw [List.mem_append]
    by_cases out : p.Exterior 0 z
    · have inside : ¬p.Exterior (span p.step n) z := by
        have := b.origin
        unfold Plan.Exterior span
        rw [sc,Int.mul_comm]
        simp only [Int.natCast_mul] at a
        omega
      obtain ⟨i,lt,eq⟩ := departed.mp (h.filled g n z out inside)
      exact Or.inl (visited.mpr ⟨i,by omega,eq⟩)
    · have := b.bounds
      have := f.nonnegative
      unfold Plan.Exterior at out
      exact Or.inr (in_box.mpr (by omega))
  have low' := (box_distinct _).length_le_of_subset low
  have high' := (distinct _ _).length_le_of_subset high
  rw [box_length,List.length_append,← Nat.mul_assoc 2 s n] at low'
  rw [box_length,Nat.mul_add,← Nat.mul_assoc] at high'
  exact ⟨low',high'⟩
end Square
end StripMotion
