import EarlyDensity
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 58000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
namespace PayAsRead

/-! No future-site knowledge is required. Test at first contact with the shell
or use the independently defined first second read. A contact need not be a
reservation, and neither event is an activation. -/
def Contact (s v : ℕ) :=
  shell (point v) = s ∧ ∀ u < v, shell (point u) ≠ s

theorem contact_before {s u : ℕ} (h : FirstSignal s u) :
    ∃ v < u, Contact s v := by
  have r : 1 < pixel u (point u) := by rw [h.2.2.1]; decide
  obtain ⟨i,_,eq,_⟩ := read_site (by decide) r
  have m := (read_spec r).1
  have e : ∃ v, shell (point v) = s := ⟨i,by rw [eq,h.2.1]⟩
  refine ⟨Nat.find e,?_,Nat.find_spec e,fun j l => Nat.find_min e l⟩
  have w : shell (point i) = s := by rw [eq,h.2.1]
  exact lt_of_le_of_lt (Nat.find_min' e w) (by omega)

def AtContact (a q : ℕ) :=
  ∀ n v, Contact (a+3+q*n) v → 2*n ≤ bigSteps v a (q*n)

/-- Either comparison may supply the certificate, independently on each
sampled shell. There is no need for any trip ratio to persist until opening. -/
def TwoChances (a q : ℕ) :=
  ∀ n v u, Contact (a+3+q*n) v → FirstSignal (a+3+q*n) u →
    2*n ≤ bigSteps v a (q*n) ∨ 2*n ≤ bigSteps u a (q*n)

theorem chances_cost {a q : ℕ} (h : TwoChances a q) : Cost a q := by
  intro n t z
  obtain ⟨u,l,r⟩ := signal_before z
  rw [show a+1+q*n+2=a+3+q*n by omega] at r
  obtain ⟨v,e,b⟩ := contact_before r
  have w (i : ℕ) (o : i ≤ t) (g : 2*n ≤ bigSteps i a (q*n)) :
      2^n ≤ entries 0 t + 1 := by
    have k := (two_per_double _ _ g).trans (step_product i a (q*n))
    have m := Nat.le_of_mul_le_mul_left k (Nat.two_pow_pos _)
    exact m.trans (Nat.succ_le_succ ((previous a i).trans (rising 0 o)))
  rcases h n v u b r with x | x
  · exact w v (by omega) x
  · exact w u (by omega) x

theorem chances_result {a q : ℕ} (hq : 0 < q) (h : TwoChances a q) :
    Renew ∧ ((fun t : ℕ => (R t : ℝ)) =Θ[atTop] fun t => Real.log t) :=
  ⟨cost_renew (chances_cost h),cost_log hq (chances_cost h)⟩

theorem contact_result {a q : ℕ} (hq : 0 < q) (h : AtContact a q) :
    Renew ∧ ((fun t : ℕ => (R t : ℝ)) =Θ[atTop] fun t => Real.log t) :=
  chances_result hq (fun n v _ b _ => Or.inl (h n v b))

#print axioms contact_before
#print axioms chances_result
#print axioms contact_result
end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
