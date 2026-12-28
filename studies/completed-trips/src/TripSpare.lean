import TripDefect
/-!
The same physical loss estimate applies to either choice of eligible trips,
with a single pool of spare sites per cut. Capacity one has a better
contraction if the number of spares can be bounded uniformly.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window Windows Filter Asymptotics Finset
open scoped Classical

noncomputable def permitted (strict : Bool) (d t : ℕ) (z : ↥(fourth d t)) : Finset ℕ :=
  if strict then (Icc 1 4).image (fun n => entries d (whenRead z.val n))
  else Icc (release d t z) (deadline d t z)

theorem actual {d t k : ℕ} (z : ↥(fourth d t)) :
    k ∈ permitted true d t z ↔ Contacts d z.val k := by
  simp [permitted,Contacts,and_assoc]

theorem included (strict : Bool) (d t : ℕ) (z : ↥(fourth d t)) :
    permitted strict d t z ⊆ Icc 1 (entries d t) := by
  intro k h
  obtain ⟨a,_,b⟩ := valid z
  have g : release d t z ≤ k ∧ k ≤ deadline d t z := by
    cases strict
    · exact mem_Icc.mp h
    · exact contact_between z ((actual z).mp h)
  exact mem_Icc.mpr ⟨a.trans g.1,g.2.trans b⟩

def Fits (strict : Bool) (q b d t : ℕ) := WithSpares (permitted strict d t) q b

theorem spare_bound {strict : Bool} {q b d t : ℕ} (h : Fits strict q b d t) :
    (fourth d t).card ≤ entries d t*q+b := by
  have g := (defect _ _ _).mp h (Icc 1 (entries d t))
  have e : confined (permitted strict d t) (Icc 1 (entries d t)) = univ := by
    ext z
    simp [confined,included strict d t z]
  rw [e] at g
  simpa [Nat.card_Icc] using g

theorem spare_budget {strict : Bool} {q b d t : ℕ} (h : Fits strict q b d t) :
    Budget.Paid q (q+2*b) d t := by
  have a := upper d t
  have u := spare_bound h
  have v : 2*entries d t ≤ crossesRing d t + 1 := by unfold entries;omega
  have w := Nat.mul_le_mul_left q v
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm q 2,Nat.mul_assoc,
    Nat.mul_comm q (entries d t)] at w
  unfold Budget.Paid
  omega

theorem earlier {strict : Bool} {q b d s t : ℕ} (st : s ≤ t) (h : Fits strict q b d t) :
    Fits strict q b d s := by
  obtain ⟨f,i,g⟩ := h
  exact ⟨f ∘ liftSite d st,i.comp (lift_inj d st),fun z => g (liftSite d st z)⟩

theorem one_two {d t : ℕ} (h : Fits false 1 2 d t) :
    60*C (d+1) t ≤ 59*C d t + 190 := by
  simpa [Budget.scale,Budget.floorCost] using Budget.paid_step (spare_budget h)

theorem log_of_fits {strict : Bool} {q b : ℕ}
    (p : ∀ t, First t → ∀ d < R t, Fits strict q b d t) :
    ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  apply Budget.budget_iff.mp
  refine ⟨q,q+2*b,1,0,fun t ht => ?_⟩
  have g : ∀ j ≤ R t, Budget.tally q (q+2*b) t j = j := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro k
      rw [Budget.tally,ite_eq_left (spare_budget (p t ht _ k)),ih (by omega)]
  rw [g _ le_rfl];omega
end TurmiteLean.Highways.PhaseOne.Returns
