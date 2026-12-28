import Vanishing
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Margin
open Memory Short MillerMirror
open Ant hiding norm step run face
open Window hiding walk

abbrev here (t : ℕ) := mirror (pos LLRRL blank t)
abbrev color (t : ℕ) := old LLRRL blank t

theorem padded (d t : ℕ) (U : Finset P) (sub : band d t ⊆ U)
    (out : ∀ z ∈ U, d < shell z) :
    snapshot d t = ∑ z ∈ U, value ((walk LLRRL blank t).symbols (mirror z)) := by
  rw [snapshot_eq,← Finset.sum_subset sub]
  · simp only [value_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, C, I, total, Nat.cast_sum]
  · intro z hz ne
    have n : z ∉ sitesRead world t := fun h => ne (Finset.mem_filter.mpr ⟨h,out z hz⟩)
    obtain ⟨h,u⟩ := not_seen t z n
    rw [value_eq,h,u];simp

theorem increment (d t : ℕ) :
    snapshot d (t+1) = snapshot d t +
      if d < shell (here t) then
        (if color t = 2 ∨ color t = 3 then (3:ℤ) else -2) else 0 := by
  classical
  let U := (band d t ∪ band d (t+1)) ∪ ({here t} : Finset P).filter (fun z => d < shell z)
  have out (z : P) (h : z ∈ U) : d < shell z := by
    simp only [U,band,Finset.mem_union,Finset.mem_filter] at h
    grind
  have p : band d t ⊆ U := fun z h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have q : band d (t+1) ⊆ U := fun z h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  rw [padded d t U p out, padded d (t+1) U q out,← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  have away (z : P) (ne : z ≠ here t) :
      value ((walk LLRRL blank (t+1)).symbols (mirror z)) -
      value ((walk LLRRL blank t).symbols (mirror z)) = 0 := by
    have k : mirror z ≠ pos LLRRL blank t := fun eq =>
      ne (by rw [here,← eq,twice])
    change value (if mirror z = pos LLRRL blank t then _ else _) - _ = 0
    rw [ite_eq_right k,sub_self]
  by_cases h : d < shell (here t)
  · have mem : here t ∈ U := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp,h⟩)
    rw [Finset.sum_eq_single_of_mem (here t) mem (fun z _ ne => away z ne),ite_eq_left h]
    have val : color t < 5 := by
      unfold color old
      rw [reflect_all]
      change (_+4)%5 < 5
      omega
    have read : (walk LLRRL blank t).symbols (pos LLRRL blank t) = color t := rfl
    change value (if mirror (here t) = pos LLRRL blank t then (color t+1)%5 else _) -
      value ((walk LLRRL blank t).symbols (mirror (here t))) = _
    rw [here,twice,ite_eq_left rfl,read]
    generalize color t = k at val ⊢
    interval_cases k <;> decide
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero (fun z hz => away z (by rintro rfl;exact h (out _ hz)))

/-- Include every cut even before it enters the record range. -/
def Solvent := ∀ d t : ℕ, snapshot d t ≤ 0
def Safe := ∀ d t : ℕ, d < shell (here t) →
  (color t = 2 ∨ color t = 3) → snapshot d t ≤ -3

theorem danger {d t : ℕ} (a : snapshot d t ≤ 0) :
    0 < snapshot d (t+1) ↔ d < shell (here t) ∧
      (color t = 2 ∨ color t = 3) ∧ -2 ≤ snapshot d t := by
  rw [increment]
  split_ifs <;> omega

theorem solvent_iff : Solvent ↔ Safe := by
  constructor
  · intro ok d t cut turn
    have h := ok d (t+1)
    rw [increment,ite_eq_left cut,ite_eq_left turn] at h
    omega
  · intro h d t
    induction t with
    | zero =>
      rw [snapshot_eq]
      simp [I,C,total,band,sitesRead]
    | succ t ih =>
      by_contra! p
      obtain ⟨c,r,l⟩ := (danger ih).mp p
      have := h d t c r
      omega

/-- A cut prepared for every right turn suffices. -/
theorem conclusion (h : Safe) :
    ((fun T : ℕ => (R T : ℝ)) =Θ[Filter.atTop] fun T : ℕ => Real.log T) ∧
    ¬ Memory.Highway Short.LLRRL blank ∧ Excursions.DeepRead Short.LLRRL blank := by
  refine board_conclusion ⟨0,fun t _ d _ => ?_⟩
  have := solvent_iff.mpr h d t
  omega
end TurmiteLean.Highways.PhaseOne.Margin
