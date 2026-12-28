import TripClock
/-! A monotone supply of potential loss sites. The first fourth read goes
on the list once for all time, even if later reads wipe the positive price.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window Windows Filter Asymptotics
open scoped Classical

noncomputable def fourth (d t : ℕ) :=
  (band (d+1) t).filter (fun z => 4 < pixel t z)

variable {d t q : ℕ}
noncomputable def release (d t : ℕ) (z : ↥(fourth d t)) := entries d (whenRead z.val 1)
noncomputable def deadline (d t : ℕ) (z : ↥(fourth d t)) := entries d (whenRead z.val 4)
def RoomAt (q d t : ℕ) := Room (release d t) (deadline d t) q
def Allocated (q d t : ℕ) := Assignment (release d t) (deadline d t) q

theorem valid (z : ↥(fourth d t)) :
    1 ≤ release d t z ∧ release d t z ≤ deadline d t z ∧
    deadline d t z ≤ entries d t := by
  obtain ⟨v,u⟩ := Finset.mem_filter.mp z.property
  exact trip_bounds (Finset.mem_filter.mp v).2 u

theorem block_test (q d t : ℕ) : Allocated q d t ↔ RoomAt q d t :=
  assign_iff _ _ _ (fun z => (valid z).2.1)

theorem upper (d t : ℕ) : snapshot (d+1) t ≤ 2 * ((fourth d t).card : ℤ) := by
  rw [Margin.padded (d+1) t _ (Finset.Subset.refl (band (d+1) t))
    (fun _ m => (Finset.mem_filter.mp m).2)]
  calc
    _ ≤ ∑ z ∈ band (d+1) t, if 4 < pixel t z then (2:ℤ) else 0 := by
        apply Finset.sum_le_sum
        intro z _
        change cost t z ≤ _
        have e := bound t z
        split
        · unfold need at e;omega
        · next u =>
          have b := paid (Nat.le_of_not_gt u)
          unfold need at b;omega
    _ = _ := by
        rw [← Finset.sum_filter]
        unfold fourth
        simp [mul_comm]

theorem slots_used (p : RoomAt q d t) :
    (fourth d t).card ≤ entries d t * q := by
  by_cases a : 1 ≤ entries d t
  · have u := p 1 (entries d t) a
    have h : jobs (release d t) (deadline d t) 1 (entries d t) = Finset.univ := by
      ext z
      simp [jobs,(valid z).1,(valid z).2.2]
    rw [h] at u
    simpa using u
  · have e : fourth d t = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z m
      have := valid (d:=d) (t:=t) ⟨z,m⟩
      omega
    simp [e]

theorem budget (p : RoomAt q d t) : Budget.Paid q q d t := by
  have a := upper d t
  have u := slots_used p
  have v : 2*entries d t ≤ crossesRing d t + 1 := by unfold entries;omega
  have w := Nat.mul_le_mul_left q v
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm q 2,Nat.mul_assoc,
    Nat.mul_comm q (entries d t)] at w
  unfold Budget.Paid
  omega

noncomputable def count (q t : ℕ) : ℕ → ℕ
| 0 => 0
| d+1 => count q t d + if RoomAt q d t then 1 else 0

theorem tally_le (q t i : ℕ) : count q t i ≤ Budget.tally q q t i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [count,Budget.tally]
    split
    · next h => rw [ite_eq_left (budget h)];omega
    · omega

theorem sufficient (h : ∃ q k a : ℕ, ∀ t, First t →
      R t ≤ k * count q t (R t) + a) :
    ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  apply Budget.budget_iff.mp
  obtain ⟨n,k,a,u⟩ := h
  exact ⟨n,n,k,a,fun t ht => (u t ht).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left k (tally_le n t (R t))) _)⟩

theorem two (p : RoomAt 2 d t) :
    70 * C (d+1) t ≤ 69 * C d t + 160 := by
  simpa [Budget.scale,Budget.floorCost] using Budget.paid_step (budget p)

end TurmiteLean.Highways.PhaseOne.Returns
